import Mathlib

/-!
# Erdős Problem #699 — Verified Partial Results Solution

Self-contained Lean 4 + Mathlib formalization of 15 partial results and structural reductions
toward Erdős Problem #699 (Erdős–Szekeres 1978), verified with zero `sorry` and standard axioms
`[propext, Classical.choice, Quot.sound]`.

## Attribution
The `WienerPnt` section (Weak Prime Number Theorem `WienerPnt.eventually_psi_abs_sub_le`, used solely
by `erdos699_linear_ratio_large_n`) is adapted from `AlexKontorovich/PrimeNumberTheoremAnd`
(commit `471f10c8`, Apache-2.0 License). All 14 remaining theorems and the short-interval
linear-ratio bridge are self-contained original proofs.
-/

-- === BEGIN SHARED PACK: pack_wiener_pnt.lean ===
private lemma _root_.Function.support_id' {α : Type*} [Zero α] :
    Function.support (fun x : α => x) = {x : α | x ≠ 0} := by
  ext x; simp [Function.mem_support]

private lemma _root_.Filter.Eventually.natCast {P : ℝ → Prop}
    (h : ∀ᶠ x : ℝ in Filter.atTop, P x) : ∀ᶠ n : ℕ in Filter.atTop, P n :=
  Filter.Tendsto.eventually tendsto_natCast_atTop_atTop h

private lemma _root_.Asymptotics.IsBigO.natCast {E F : Type*} [Norm E] [Norm F]
    {f : ℝ → E} {g : ℝ → F} (h : f =O[Filter.atTop] g) :
    (fun n : ℕ => f n) =O[Filter.atTop] (fun n : ℕ => g n) :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

private lemma _root_.Asymptotics.IsBigO.sq {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : f =O[l] g) : (fun x => f x ^ 2) =O[l] (fun x => g x ^ 2) := by
  simpa only [pow_two] using h.mul h

private lemma _root_.Asymptotics.IsBigO.add_isLittleO_right {α : Type*} {l : Filter α}
    {f g : α → ℝ} (h : g =o[l] f) : f =O[l] (fun x => f x + g x) := by
  have h2 : (fun x => f x + g x) - f = g := by ext x; simp
  have h1 : Asymptotics.IsEquivalent l (fun x => f x + g x) f := by
    rw [Asymptotics.IsEquivalent, h2]; exact h
  exact h1.symm.isBigO

namespace WienerPnt
section PackSmoothExistence

open MeasureTheory Set Real
open scoped ContDiff

private lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

private lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have hset : Ioo (1 / 2 : ℝ) 2 ∩ {x : ℝ | ¬x = 0} ∩ Ici 0 = Ioo (1 / 2) 2 := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq, mem_Ici]
        constructor
        · intro hx; exact hx.1.1
        · intro hx; exact ⟨⟨hx, by linarith [hx.1]⟩, by linarith [hx.1]⟩
      rw [hset, volume_Ioo, ENNReal.ofReal_pos, sub_pos]
      norm_num
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith
end PackSmoothExistence
section PackSobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

private lemma CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

private lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
private lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

def ofReal (f : CS n ℝ) : CS n ℂ := ⟨fun x => (f.toFun x : ℂ),
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := Complex.ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f.toFun
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

private lemma neg_apply {x : ℝ} : f.neg.toFun x = - (f.toFun x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f.toFun, f.h1.const_smul R, f.h2.smul_left⟩

private lemma smul_apply : (CS.smul R f).toFun x = R • f.toFun x := rfl

private lemma continuous (f : CS n E) : Continuous f.toFun := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f.toFun
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

private lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f.toFun (f.deriv.toFun x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

private lemma deriv_apply {f : CS (n + 1) E} {x : ℝ} : f.deriv.toFun x = _root_.deriv f.toFun x := rfl

private lemma deriv_smul {f : CS (n + 1) E} : (CS.smul R f).deriv = CS.smul R f.deriv := by
  apply CS.ext; intro x ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g.toFun R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

private lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = CS.smul R⁻¹ (f.deriv.scale R) := by
  apply CS.ext; intro v ; by_cases hR : R = 0
  · simp [hR, scale, deriv, smul_apply]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

private lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv.toFun v = R⁻¹ • f.deriv.toFun (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

private lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R).toFun (R⁻¹ • _root_.deriv f.toFun (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

private lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => (f.scale R).toFun x) atTop (𝓝 (f.toFun 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

private lemma bounded : ∃ C, ∀ v, ‖f.toFun v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

private lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g.toFun x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

private lemma le_one (g : trunc) (x : ℝ) : g.toFun x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

private lemma zero (g : trunc) : g.toFun =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

private lemma zero_at {g : trunc} : g.toFun 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

private lemma continuous (f : W1 n E) : Continuous f.toFun := f.smooth.continuous

private lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f.toFun :=
  f.smooth.differentiable (by simp)

private lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f.toFun
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

private lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f.toFun (f.deriv.toFun x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f.toFun - g.toFun
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f.toFun := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g.toFun := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

private lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

private lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f.toFun, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

def mulC (g : CS 2 ℂ) (f : W21) : CS 2 ℂ :=
  ⟨g.toFun * f.toFun, g.h1.mul f.smooth, g.h2.mul_right⟩

def mulR (g : CS 2 ℝ) (f : W21) : CS 2 ℂ :=
  mulC g.ofReal f

private lemma hf (f : W21) : Integrable f.toFun := f.integrable zero_le_two

private lemma hf' (f : W21) : Integrable (deriv f.toFun) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

private lemma hf'' (f : W21) : Integrable (deriv (deriv f.toFun))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

private theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => W21.norm (f.sub (W21.ofCS2 (W21.mulR (g.toCS.scale R) f))).toFun) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := g.toCS.deriv
  let g'' := g'.deriv
  let h R v := 1 - (g.toCS.scale R).toFun v
  let h' R := (g.toCS.scale R).deriv.neg
  let h'' R := (g.toCS.scale R).deriv.deriv.neg

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => ((h' R).toFun v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => ((h'' R).toFun v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) ((h' R).toFun v) v := by
    convert! CS.hasDerivAt_scale g.toCS R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', CS.neg_apply, show g.toCS.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R).toFun ((h'' R).toFun v) v := ((g.toCS.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f.toFun v)) atTop (𝓝 0)
  · ext R ; congr ; ext v ; simp [h, sub_mul, W1.sub, W21.ofCS2, W21.mulR, W21.mulC, CS.ofReal]
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f.toFun v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f.toFun a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖(h'' R).toFun v * f.toFun v + 2 * (h' R).toFun v * f'.toFun v + h R v * f''.toFun v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f.toFun v)) v =
          (h'' R).toFun v * f.toFun v + 2 * (h' R).toFun v * f'.toFun v + h R v * f''.toFun v := by
        have df v : HasDerivAt f.toFun (f'.toFun v) v := f.hasDerivAt v
        have df' v : HasDerivAt f'.toFun (f''.toFun v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f.toFun v) ((h' R).toFun v * f.toFun v + h R v * f'.toFun v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => (h' R).toFun v * f.toFun v) ((h'' R).toFun v * f.toFun v + (h' R).toFun v * f'.toFun v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f'.toFun v) ((h' R).toFun v * f'.toFun v + h R v * f''.toFun v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f.toFun v) = fun v => (h' R).toFun v * f.toFun v + h R v * f'.toFun v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f.toFun v‖ + 2 * c1 * ‖f'.toFun v‖ + ‖f''.toFun v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |(h' R).toFun v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |(h'' R).toFun v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g'.toFun =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g''.toFun =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, (h'' R).toFun v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, (h' R).toFun v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', CS.neg_apply, mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h, g.zero_at] using! ((g.toCS.tendsto_scale v).const_sub 1).ofReal.mul (tendsto_const_nhds (x := f''.toFun v))
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end PackSobolev
section PackFourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

section lemmas

private theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp)

private theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

private lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

private theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  convert! (hasDerivAt_fourierChar (-x * u)).scomp x l2 using 1
  change _ = ((-u : ℝ) : ℂ) * _
  simp [e_apply] ; ring

private lemma fourierIntegral_deriv_aux2 (e : ℝ →ᵇ ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (⇑e * f) :=
  hf.bdd_mul e.continuous.aestronglyMeasurable (ae_of_all _ e.norm_coe_le_norm)

private lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

private lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

private lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def, F_neg] using F_add hf hg.neg x

private lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

private theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 f.toFun u =
      𝓕 (fun u : ℝ => (f.toFun u - (1 / (4 * π ^ 2)) * deriv^[2] f.toFun u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f.toFun) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f.toFun := f.differentiable
  have l5 : Differentiable ℝ (deriv f.toFun) := f.deriv.differentiable
  have h_eq : (fun x : ℝ => (f.toFun x - (1 / (4 * (π : ℂ) ^ 2)) * deriv^[2] f.toFun x : ℂ)) = (fun x : ℝ => f.toFun x - (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f.toFun) x) := by funext x; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; ring
  rw [h_eq, F_sub f.hf l1, F_mul]
  simp [add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

private lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

/-- If, eventually in `T`, the integrand `f T` is bounded on `uIoc lo hi` by `B T`
and `B T * |hi - lo| → 0`, then the interval integral `∫ x in lo..hi, f T x → 0`. -/
private lemma tendsto_intervalIntegral_zero_of_uniform_norm_bound
    {f : ℝ → ℝ → ℂ} {lo hi : ℝ} {B : ℝ → ℝ}
    (hB : Filter.Tendsto (fun T : ℝ => B T * |hi - lo|) Filter.atTop (nhds 0))
    (hf : ∀ᶠ T in Filter.atTop, ∀ x ∈ Set.uIoc lo hi, ‖f T x‖ ≤ B T) :
    Filter.Tendsto (fun T : ℝ => ∫ x in lo..hi, f T x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hB
  filter_upwards [hf] with T hT
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hT x hx)

/-- The decay `K * (log (T + 2) / (T + 2)) → 0` as `T → ∞`, for any constant `K`. -/
private lemma tendsto_const_mul_log_add_two_div_add_two_atTop (K : ℝ) :
    Filter.Tendsto (fun T : ℝ => K * (Real.log (T + 2) / (T + 2)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0))
  have hshift : Filter.Tendsto (fun T : ℝ => Real.log (T + 2) / (T + 2))
      Filter.atTop (nhds 0) := by
    have := h0.comp (tendsto_atTop_add_const_right Filter.atTop 2 tendsto_id)
    simpa [Function.comp_def] using this
  simpa using hshift.const_mul K

/-- Fourier-transform decay from an integrable derivative: for integrable,
differentiable `g` with integrable derivative, `‖𝓕 g w‖ ≤ (∫ ‖deriv g x‖) / (2π·|w|)`. -/
private lemma norm_fourier_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / ((2 * Real.pi) * |w|) := by
  have hmul :
      𝓕 (deriv g) w = (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w := by
    have h := congrFun (Real.fourier_deriv hg hdiff hg') w
    simpa [smul_eq_mul, mul_assoc] using h
  have h_fourier :
      ‖𝓕 (deriv g) w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ)
      (deriv g) w
  have hleft :
      ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ =
        ‖(2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w‖ := by
    have htwopi : ‖(2 * ↑Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
    have hwc : ‖(w : ℂ)‖ = |w| := by rw [norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, htwopi, norm_I, hwc]
    ring
  have hmain : ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    rw [hleft, ← hmul]
    exact h_fourier
  have hpos : 0 < (2 * Real.pi) * |w| := by
    positivity
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)

/-- The oscillatory-integral form of the decay bound: for `0 < T`,
`‖∫ g y · exp(T·i·y)‖ ≤ (∫ ‖deriv g x‖) / T`. -/
private lemma norm_oscillatory_integral_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : 0 < T) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / T := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT.ne') (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = T := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    have hneg : -T / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hT) htwopi_pos
    rw [abs_of_neg hneg]
    field_simp [Real.pi_ne_zero]
  rw [hden]

/-- The `|T|` variant of the oscillatory-integral decay bound: for `T ≠ 0`,
`‖∫ g y · exp(T·i·y)‖ ≤ (∫ ‖deriv g x‖) / |T|`. -/
private lemma norm_oscillatory_integral_le_integral_deriv_div_abs
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : T ≠ 0) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / |T| := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = |T| := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    rw [abs_div, abs_neg, abs_of_pos htwopi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hden]
end PackFourier
section PackWiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

private lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

private theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

private lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

-- TODO - add to mathlib

private lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

private lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

private lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

private lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

private lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩

private lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

private lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

private lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

private lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

private lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  dsimp [Real.fourierChar, Circle.exp]

  simp_rw [mul_smul_comm, ← smul_mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  have hfc (a : ℝ) : (𝐞 (-(t * (a / (2 * π)))) • ((rexp (-a * (σ' - 1)) : ℝ) : ℂ)) =
      Complex.exp (2 * ↑π * -(↑t * (↑a / (2 * ↑π))) * I) * Complex.exp (-↑a * (↑σ' - 1)) := by
    rw [Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_exp]
    congr 1; congr 1; push_cast; ring
    congr 1; push_cast; ring
  refine Eq.trans (b := ∫ a in Ici (-log x), Complex.exp (2 * ↑π * -(↑t * (↑a / (2 * ↑π))) * I) * Complex.exp (-↑a * (↑σ' - 1))) ?_ ?_
  · congr 1; funext a; exact hfc a
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

private lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

private theorem prelim_decay (ψ : ℝ → ℂ) (u : ℝ) : ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ ∫ t, ‖ψ t‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm ..
private lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 f.toFun u‖ ≤ W21.norm f.toFun * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

private lemma decay_bounds_aux {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) :
    ∫ t, ‖f t‖ ≤ π * A := by
  have l1 : Integrable (fun x ↦ A * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul A
  simp_rw [← integral_univ_inv_one_add_sq, mul_comm, ← integral_const_mul]
  exact integral_mono (l1.mono' hf (Eventually.of_forall h)).norm l1 h

private theorem decay_bounds_W21 (f : W21) (hA : ∀ t, ‖f.toFun t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv (deriv f.toFun) t‖ ≤ A / (1 + t ^ 2)) (u) :
    ‖𝓕 f.toFun u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  have l0 : 1 * (4 * π)⁻¹ * A = (4 * π ^ 2)⁻¹ * (π * A) := by field_simp
  have l1 : ∫ (v : ℝ), ‖f.toFun v‖ ≤ π * A := by
    apply decay_bounds_aux f.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA
  have l2 : ∫ (v : ℝ), ‖deriv (deriv f.toFun) v‖ ≤ π * A := by
    apply decay_bounds_aux f.deriv.deriv.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA'
  apply decay_bounds_key f u |>.trans
  simp_rw [W21.norm, div_eq_mul_inv, add_mul, l0] ; gcongr

private lemma decay_bounds (ψ : CS 2 ℂ) (hA : ∀ t, ‖ψ.toFun t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv^[2] ψ.toFun t‖ ≤ A / (1 + t ^ 2)) :
    ‖𝓕 ψ.toFun u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  exact decay_bounds_W21 (W21.ofCS2 ψ) hA hA' u

private lemma decay_bounds_cor_aux (ψ : CS 2 ℂ) : ∃ C : ℝ, ∀ u, ‖ψ.toFun u‖ ≤ C / (1 + u ^ 2) := by
  have l1 : HasCompactSupport (fun u : ℝ => ((1 + u ^ 2) : ℝ) * ψ.toFun u) := by exact ψ.h2.mul_left
  have := ψ.h1.continuous
  obtain ⟨C, hC⟩ := l1.exists_bound_of_continuous (by fun_prop)
  refine ⟨C, fun u => ?_⟩
  specialize hC u
  simp only [norm_mul, Complex.norm_real, norm_of_nonneg (one_add_sq_pos u).le] at hC
  rwa [le_div_iff₀' (one_add_sq_pos _)]

private lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 ψ.toFun u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

private lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 ψ.toFun) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

private lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 ψ.toFun (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 ψ.toFun (u / c)) volume := by
    exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner ψ.hf).comp (continuous_id.div_const c)).aestronglyMeasurable
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

private lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
private lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 ψ.toFun (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 ψ.toFun
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ.toFun t * x ^ (t * I) := by
  have hint : Integrable ψ.toFun := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ.toFun t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ.toFun t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ.toFun a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ.toFun a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

private lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

private lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

private lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

private lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

private lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
private lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
private lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
private lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

private lemma nnabla_cast (u : ℝ → E) [Sub E] : nnabla u ∘ ((↑) : ℕ → ℝ) = nnabla (u ∘ (↑)) := by
  ext n ; simp [nnabla]

end nabla

private lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, Finset.sum_range_add, Finset.sum_range_one, add_comm 1] ; rfl

private lemma Finset.sum_shift_front' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = (fun _ => u 0) + cumsum (shift u) := by
  ext n ; apply Finset.sum_shift_front

private lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

private lemma Finset.sum_shift_back' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = cumsum u + u := by
  ext n ; apply Finset.sum_shift_back

private lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

private lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  have h := summation_by_parts (a := a) (b := b) (A := cumsum a) (n := n) (by ext m; simp [nabla, cumsum, Finset.sum_range_succ])
  simpa only [cumsum, nabla, Pi.mul_apply, Finset.sum_range_zero, zero_mul, sub_zero] using h

private lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

private lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

private lemma _root_.Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

private lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

private lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

private lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

private lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

private lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

private lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg (fun n _ ↦ ha n)) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

private lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

private lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

private lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

private lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

private lemma isBigO_pow_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun x : ℝ => x ^ m) =O[atTop] (fun x : ℝ => x ^ n) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with x l1
  simpa [abs_eq_self.mpr (zero_le_one.trans l1)] using pow_le_pow_right₀ l1 h

private lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

private lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

private lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

private lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

private lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

private lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

private lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

private theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

private lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

private lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

private lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

private lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

private lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

private lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

private lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
private theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

private lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr e2.le), Real.norm_of_nonneg (inv_nonneg.mpr e1.le)]
    exact inv_anti₀ e1 e3

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

private lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

private lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

private lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

private theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 ψ.toFun (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 ψ.toFun (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

private theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

private theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 ψ.toFun (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 ψ.toFun (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

private theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ.toFun t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ.toFun t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ.toFun = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ.toFun)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ.toFun)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ.toFun a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ.toFun
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ.toFun := fun a ↦ h (subset_tsupport ψ.toFun a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

private lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 ψ.toFun (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 ψ.toFun (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ.toFun t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby (W21.ofCS2 ψ) (by linarith)
  have l2 := limiting_fourier_lim2 A (W21.ofCS2 ψ) hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

private lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_eq]
    congr 1; ext t
    rw [mul_comm (f t), Circle.smul_def, Real.fourierChar_apply]
    congr 1; congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; field_simp [Real.pi_ne_zero]
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

private lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 ψ.toFun (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 ψ.toFun (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

private lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

private lemma one_div_sub_one (n : ℕ) : 1 / (↑(n - 1) : ℝ) ≤ 2 / n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 => { norm_cast ; rw [div_le_div_iff₀] <;> simp [mul_add] <;> linarith }

private lemma quadratic_pos (a b c x : ℝ) (ha : 0 < a) (hΔ : discrim a b c < 0) :
    0 < a * x ^ 2 + b * x + c := by
  have l1 : a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 - discrim a b c / (4 * a) := by
    simp only [discrim]; field_simp; ring
  have l2 : 0 < - discrim a b c := by linarith
  rw [l1, sub_eq_add_neg, ← neg_div] ; positivity

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

noncomputable def pp' (a x : ℝ) : ℝ := a ^ 2 * (2 * (x + 1))

private lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

private lemma pp_deriv (a x : ℝ) : HasDerivAt (pp a) (pp' a x) x := by
  unfold pp pp'
  simpa using hasDerivAt_id x |>.add_const 1 |>.pow 2 |>.const_mul _

private lemma pp_deriv_eq (a : ℝ) : deriv (pp a) = pp' a := by
  ext x ; exact pp_deriv a x |>.deriv

private lemma pp'_deriv (a x : ℝ) : HasDerivAt (pp' a) (a ^ 2 * 2) x := by
  simpa using! hasDerivAt_id x |>.add_const 1 |>.const_mul 2 |>.const_mul (a ^ 2)

private lemma pp'_deriv_eq (a : ℝ) : deriv (pp' a) = fun _ => a ^ 2 * 2 := by
  ext x ; exact pp'_deriv a x |>.deriv

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

private lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

private lemma hh_le (a t : ℝ) (ht : 0 ≤ t) : |hh a t| ≤ t⁻¹ := by
  by_cases h0 : t = 0
  · simp [hh, h0]
  replace ht : 0 < t := lt_of_le_of_ne ht (by tauto)
  unfold hh
  rw [abs_inv, inv_le_inv₀ (by positivity) ht, abs_mul, abs_eq_self.mpr ht.le]
  convert_to! t * 1 ≤ _
  · simp
  apply mul_le_mul le_rfl ?_ zero_le_one ht.le
  rw [abs_eq_self.mpr (by positivity)]
  simp only [le_add_iff_nonneg_right]
  positivity

private lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

private lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

private lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

private lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

private lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

private lemma gg_l1 {x : ℝ} (hx : 0 < x) (n : ℕ) : |gg x n| ≤ 1 / n := by
  simp only [gg_of_hh hx.ne.symm, one_div, mul_inv_rev, abs_mul]
  apply mul_le_mul le_rfl (hh_le _ _ (by positivity)) (by positivity) (by positivity) |>.trans
    (le_of_eq ?_)
  simp [abs_inv, abs_eq_self.mpr hx.le] ; field_simp

private lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

private lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

private lemma sum_telescopic (a : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - a 0 := by
  apply Finset.sum_range_sub

private lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg (fun n _ ↦ hf n)) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg (fun n _ ↦ hf n)

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

private lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

private lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

private lemma cancel_main {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) (hn : 2 ≤ n) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  convert! cancel_aux' hf hg hf' hg' n using 1
  match n with
  | n + 2 => simp only [cumsum_succ] ; push_cast ; ring

private lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

private theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

private lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    gconvert k2 using 5 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

private lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

private lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

private lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

private lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

private lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

private lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
private lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 ψ.toFun (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ.toFun * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

private lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 ψ.toFun (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ.toFun))

private lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 ψ.toFun (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ.toFun • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 ψ.toFun (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ.toFun)) l6

private lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 ψ.toFun (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ.toFun * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

private lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 ψ.toFun (u / (2 * π))‖ ≤ W21.norm ψ.toFun * (2 * π ^ 2) := by

  have key a : ‖𝓕 ψ.toFun (a / (2 * π))‖ ≤ W21.norm ψ.toFun * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ.toFun * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 ψ.toFun (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ.toFun)).mono' ?_ ?_).integrableOn
    · exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner ψ.hf).comp (continuous_id.div_const _)).norm.aestronglyMeasurable
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

private lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 ψ.toFun (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 ψ.toFun (u / (2 * π))‖ ≤
      W21.norm ψ.toFun * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

private lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 ψ.toFun (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 ψ.toFun (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ.toFun) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := W21.mulR (g.toCS.scale R) ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R).toFun) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ.sub (W21.ofCS2 (Ψ R))).toFun) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ.sub (W21.ofCS2 (Ψ R))).toFun‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ.sub (W21.ofCS2 (Ψ R))) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (ψ.toFun - (Ψ R).toFun) x = 𝓕 ψ.toFun x - 𝓕 (Ψ R).toFun x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (W21.ofCS2 (Ψ R)) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ.sub (W21.ofCS2 (Ψ R))).toFun = S1 x ψ.toFun - S1 x (Ψ R).toFun := by
    simp only [one_div, mul_inv_rev, W1.sub, W21.ofCS2, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (W21.ofCS2 (Ψ R)) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ.sub (W21.ofCS2 (Ψ R))).toFun = S2 x ψ.toFun - S2 x (Ψ R).toFun := by
    simp only [W1.sub, W21.ofCS2, S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (W21.ofCS2 (Ψ R)).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ.sub (W21.ofCS2 (Ψ R))).toFun = S x ψ.toFun - S x (Ψ R).toFun := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

private lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 (W1.of_Schwartz ψ) hf hcheby hG hG'

-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

private lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

private lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

private lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

private lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

private lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

private theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

private lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

private theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

private lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

private lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

private theorem set_integral_ofReal {f : ℝ → ℝ} {s : Set ℝ} : ∫ x in s, (f x : ℂ) = ∫ x in s, f x :=
  integral_ofReal

private lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n => (f n : ℂ)) σ'))
    (hcheby : cheby (fun n => (f n : ℂ))) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ' G (fun n => (f n : ℂ)) hf hcheby hG hG' l1 l2 l3)
  simp [Ψ'] at key ; norm_cast at key

private lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

private lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

private lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

private lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

private lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C (fun n => (f n : ℂ))) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

private lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C (fun n => (f n : ℂ))) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

private lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

private lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

private lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

private lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

private theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

private lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n => (f n : ℂ)) σ'))
    (hcheby : cheby (fun n => (f n : ℂ))) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

private lemma le_floor_mul_iff (hb : 0 ≤ b) (hx : 0 < x) : n ≤ ⌊b * x⌋₊ ↔ n / x ≤ b := by
  rw [div_le_iff₀ hx, Nat.le_floor_iff] ; positivity

private lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

private lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

private lemma mem_Icc_iff_div (hb : 0 ≤ b) (hx : 0 < x) : n ∈ Finset.Icc ⌈a * x⌉₊ ⌊b * x⌋₊ ↔ n / x ∈ Icc a b := by
  rw [Finset.mem_Icc, mem_Icc, ceil_mul_le_iff hx, le_floor_mul_iff hb hx]

private lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

private lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

private lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n => (f n : ℂ)) σ'))
    (hcheby : cheby (fun n => (f n : ℂ))) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

private lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n => (f n : ℂ)) σ'))
    (hcheby : cheby (fun n => (f n : ℂ))) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`

/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

private lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

private lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

private lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby (fun n => (f n : ℂ))) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

private theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n => (f n : ℂ)) σ'))
    (hcheby : cheby (fun n => (f n : ℂ))) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

private theorem vonMangoldt_cheby : cheby (fun n => (Λ n : ℂ)) := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

private theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries (fun n => (Λ n : ℂ)) s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby (fun n => (Λ n : ℂ)) := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm (fun n => (Λ n : ℂ)) σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

-- #print axioms WeakPNT

private theorem eventually_psi_abs_sub_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤ ε * (m : ℝ) := by
  have h_lim := WeakPNT
  rw [Metric.tendsto_atTop] at h_lim
  obtain ⟨N, hN⟩ := h_lim (ε / 4) (by linarith)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, 4 / ε + 4 ≤ (M0 : ℝ) := exists_nat_ge (4 / ε + 4)
  filter_upwards [Filter.eventually_ge_atTop (max (max N M0) 4)] with m hm
  have hmN : N ≤ m + 1 := by omega
  have hmM0 : M0 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
  have hdist := hN (m + 1) hmN
  rw [Real.dist_eq] at hdist
  have hsum : cumsum ArithmeticFunction.vonMangoldt (m + 1) =
      ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k := by
    simp only [cumsum]
    have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), h0, zero_add]
  have hrew : (∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) / ((m + 1 : ℕ) : ℝ) - 1 =
      ((∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
    field_simp [hm1_pos.ne']
  rw [hsum, hrew, abs_div, abs_of_pos hm1_pos, div_lt_iff₀ hm1_pos] at hdist
  have htri : |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - ((m + 1 : ℕ) : ℝ)| + 1 := by
    have heq : (∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ) =
        ((∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - ((m + 1 : ℕ) : ℝ)) + 1 := by
      push_cast; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by norm_num)
  have hm_ge : 4 / ε + 4 ≤ (m : ℝ) := le_trans hM0 (by exact_mod_cast hmM0)
  have h1_le : (1 : ℝ) ≤ (ε / 4) * (m : ℝ) := by
    have : 4 / ε ≤ (m : ℝ) := by linarith
    have := (div_le_iff₀ hε).mp this
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    push_cast; linarith
  have hstep : (ε / 4) * ((m + 1 : ℕ) : ℝ) + 1 ≤ ε * (m : ℝ) := by
    nlinarith
  linarith

end PackWiener
end WienerPnt
-- === END SHARED PACK: pack_wiener_pnt.lean ===
namespace Erdos699

private def c6_smoothPart (m i : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· < i), p ^ m.factorization p

private def c6_primeCountLt (i : ℕ) : ℕ :=
  ((Finset.range i).filter Nat.Prime).card

private def c8_roughPart (m i : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => i ≤ p), p ^ m.factorization p

private lemma c8_smooth_mul_rough (m i : ℕ) (hm : m ≠ 0) :
    c6_smoothPart m i * c8_roughPart m i = m := by
  unfold c6_smoothPart c8_roughPart
  have hself : m.factorization.prod (fun p k => p ^ k) = m :=
    Nat.prod_factorization_pow_eq_self hm
  have hdef : m.factorization.prod (fun p k => p ^ k) =
      ∏ p ∈ m.factorization.support, p ^ m.factorization p := rfl
  rw [hdef] at hself
  rw [Nat.support_factorization] at hself
  have hsplit := Finset.prod_filter_mul_prod_filter_not m.primeFactors
    (fun p => p < i) (fun p => p ^ m.factorization p)
  have hcongr : m.primeFactors.filter (fun p => ¬p < i) =
      m.primeFactors.filter (fun p => i ≤ p) := by
    apply Finset.filter_congr
    intro p _hp
    simp [not_lt]
  rw [hcongr] at hsplit
  exact hsplit.trans hself

private lemma c8_prime_pow_choose_le (n i p : ℕ) (_hp : Nat.Prime p) (hn : 0 < n)
    (_hi : i ≤ n) : p ^ ((n.choose i).factorization p) ≤ n := by
  exact Nat.pow_factorization_choose_le hn

private lemma c10_smoothPart_le_pow_primeCount (n i : ℕ) (hn : 0 < n) (hi : i ≤ n) :
    c6_smoothPart (n.choose i) i ≤ n ^ c6_primeCountLt i := by
  have h_each : ∀ p ∈ (n.choose i).primeFactors.filter (fun p => p < i),
      p ^ (n.choose i).factorization p ≤ n := by
    intro p hp
    have hmem : p ∈ (n.choose i).primeFactors := Finset.mem_of_mem_filter p hp
    have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hmem).1
    exact c8_prime_pow_choose_le n i p hprime hn hi
  have hprod : ∏ p ∈ (n.choose i).primeFactors.filter (fun p => p < i),
      p ^ (n.choose i).factorization p
      ≤ n ^ ((n.choose i).primeFactors.filter (fun p => p < i)).card :=
    Finset.prod_le_pow_card _ _ _ h_each
  have hcard_le : ((n.choose i).primeFactors.filter (fun p => p < i)).card
      ≤ c6_primeCountLt i := by
    unfold c6_primeCountLt
    apply Finset.card_le_card
    intro p hp
    have hmem : p ∈ (n.choose i).primeFactors := Finset.mem_of_mem_filter p hp
    have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hmem).1
    have hlt : p < i := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr hlt
    · exact hprime
  unfold c6_smoothPart
  calc ∏ p ∈ (n.choose i).primeFactors.filter (fun p => p < i),
        p ^ (n.choose i).factorization p
      ≤ n ^ ((n.choose i).primeFactors.filter (fun p => p < i)).card := hprod
    _ ≤ n ^ c6_primeCountLt i := Nat.pow_le_pow_right hn hcard_le

private lemma c10_choose_le_smooth_mul (n i j : ℕ) (hi_n : i ≤ n) (hij : i ≤ j)
    (h_dvd : c8_roughPart (n.choose i) i ∣ j.choose i) :
    n.choose i ≤ j.choose i * c6_smoothPart (n.choose i) i := by
  have hpos : 0 < n.choose i := Nat.choose_pos hi_n
  have hne : n.choose i ≠ 0 := ne_of_gt hpos
  have hmul := c8_smooth_mul_rough (n.choose i) i hne
  have hj_pos : 0 < j.choose i := Nat.choose_pos hij
  have hle : c8_roughPart (n.choose i) i ≤ j.choose i :=
    Nat.le_of_dvd hj_pos h_dvd
  calc n.choose i = c6_smoothPart (n.choose i) i * c8_roughPart (n.choose i) i := hmul.symm
    _ ≤ c6_smoothPart (n.choose i) i * j.choose i :=
      Nat.mul_le_mul_left _ hle
    _ = j.choose i * c6_smoothPart (n.choose i) i := Nat.mul_comm _ _

private lemma c10_factorization_le_of_no_gcd (n i j p : ℕ) (hij : i ≤ j) (hjn : j ≤ n)
    (_hp : Nat.Prime p) (_hip : i ≤ p) (hM : p ∣ n.choose i)
    (hno : ¬ p ∣ (n.choose i).gcd (n.choose j)) :
    (n.choose i).factorization p ≤ (j.choose i).factorization p := by
  have hne_nj : n.choose j ≠ 0 := ne_of_gt (Nat.choose_pos hjn)
  have hne_ji : j.choose i ≠ 0 := ne_of_gt (Nat.choose_pos hij)
  have hi_n : i ≤ n := le_trans hij hjn
  have hne_ni : n.choose i ≠ 0 := ne_of_gt (Nat.choose_pos hi_n)
  have hsub_le : j - i ≤ n - i := Nat.sub_le_sub_right hjn i
  have hne_nmi : (n - i).choose (j - i) ≠ 0 :=
    ne_of_gt (Nat.choose_pos hsub_le)
  have hident : n.choose j * j.choose i
      = n.choose i * (n - i).choose (j - i) := by
    apply Nat.choose_mul; assumption
  have h_not_dvd_J : ¬ p ∣ n.choose j := by
    intro hJ
    exact hno (Nat.dvd_gcd hM hJ)
  have hfacJ : (n.choose j).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h_not_dvd_J
  have h_eq : (n.choose j * j.choose i).factorization p
      = (n.choose i * (n - i).choose (j - i)).factorization p := by
    rw [hident]
  rw [Nat.factorization_mul hne_nj hne_ji, Nat.factorization_mul hne_ni hne_nmi,
    Finsupp.add_apply, Finsupp.add_apply] at h_eq
  rw [hfacJ] at h_eq
  omega

private def c11_primorial (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, p

private lemma c12_prime_not_dvd_factorial (p i : ℕ) (hp : Nat.Prime p) (hi : i < p) :
    ¬ p ∣ Nat.factorial i := by
  intro hd
  have hle := hp.dvd_factorial.mp hd
  omega

private lemma c12_prime_dvd_choose_of_mem_interval (n i p : ℕ) (hp : Nat.Prime p)
    (hi : i < p) (hle : p ≤ n) (hlt : n - i < p) (hin : i ≤ n) :
    p ∣ n.choose i := by
  have h1 : p ∣ Nat.factorial n := hp.dvd_factorial.mpr hle
  have hni : ¬ p ∣ Nat.factorial i :=
    c12_prime_not_dvd_factorial p i hp hi
  have hni2 : ¬ p ∣ Nat.factorial (n - i) :=
    c12_prime_not_dvd_factorial p (n - i) hp (by omega)
  have hD : ¬ p ∣ (Nat.factorial i * Nat.factorial (n - i)) := by
    intro hd
    rcases (hp.prime.dvd_mul.mp hd) with h | h
    · exact hni h
    · exact hni2 h
  have hbase := Nat.choose_mul_factorial_mul_factorial hin
  rw [mul_assoc] at hbase
  rw [← hbase] at h1
  rcases (hp.prime.dvd_mul.mp h1) with h | h
  · exact h
  · exact absurd h hD

private lemma c13_choose_two_mul_add_one_le (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    apply Nat.choose_symm_of_eq_add
    omega
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hmem1 : m ∈ Finset.range (2 * m + 2) := by
    simp only [Finset.mem_range]
    omega
  have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := by
    simp only [Finset.mem_range]
    omega
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hle : ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k ≤
      ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hpair : ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k =
      (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [hpair, hsym, hsum] at hle
  have hpow : (2 : ℕ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    have h4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have h2 : (2 : ℕ) ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := pow_succ 2 (2 * m)
    omega
  rw [hpow] at hle
  omega

private lemma c13_coprime_prod_primes :
    ∀ (t : Finset ℕ), (∀ q ∈ t, Nat.Prime q) → ∀ (a : ℕ), Nat.Prime a →
      a ∉ t → Nat.Coprime a (∏ q ∈ t, q) := by
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _ a _ _
    simp
  | insert b s hnot ih =>
    intro hpr a hpa hmem
    rw [Finset.prod_insert hnot]
    have hpb : Nat.Prime b := hpr b (Finset.mem_insert_self b s)
    have hps : ∀ q ∈ s, Nat.Prime q :=
      fun q hq => hpr q (Finset.mem_insert_of_mem hq)
    have hne : a ≠ b := by
      intro heq
      rw [heq] at hmem
      exact hmem (Finset.mem_insert_self b s)
    have hnotin : a ∉ s := fun h => hmem (Finset.mem_insert_of_mem h)
    have h1 : Nat.Coprime a b := (Nat.coprime_primes hpa hpb).mpr hne
    have h2 : Nat.Coprime a (∏ q ∈ s, q) := ih hps a hpa hnotin
    exact h1.mul_right h2

private lemma c13_prod_primes_dvd (C : ℕ) :
    ∀ (t : Finset ℕ), (∀ q ∈ t, Nat.Prime q) → (∀ q ∈ t, q ∣ C) →
      ∏ q ∈ t, q ∣ C := by
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _ _
    simp
  | insert b s hnot ih =>
    intro hpr hdvd
    rw [Finset.prod_insert hnot]
    have hps : ∀ q ∈ s, Nat.Prime q :=
      fun q hq => hpr q (Finset.mem_insert_of_mem hq)
    have hds : ∀ q ∈ s, q ∣ C :=
      fun q hq => hdvd q (Finset.mem_insert_of_mem hq)
    have hdb : b ∣ C := hdvd b (Finset.mem_insert_self b s)
    have hpb : Nat.Prime b := hpr b (Finset.mem_insert_self b s)
    have hprod : ∏ q ∈ s, q ∣ C := ih hps hds
    have hcop : Nat.Coprime b (∏ q ∈ s, q) :=
      c13_coprime_prod_primes s hps b hpb hnot
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdb hprod

private lemma c13_primorial_Ioc_dvd_choose (m : ℕ) (_hm : 1 ≤ m) :
    ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ∣
      (2 * m + 1).choose m := by
  have hmem : ∀ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime,
      p ∣ (2 * m + 1).choose m := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hlt, hle⟩, hpp⟩ := hp
    exact c12_prime_dvd_choose_of_mem_interval (2 * m + 1) m p hpp (by omega) hle
      (by omega) (by omega)
  have hprime : ∀ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime,
      Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact hp.2
  exact c13_prod_primes_dvd ((2 * m + 1).choose m) _ hprime hmem

private theorem c14_primorial_eq_of_not_prime (n : ℕ) (h : ¬ Nat.Prime (n + 1)) :
    c11_primorial (n + 1) = c11_primorial n := by
  unfold c11_primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [h]

private theorem c14_primorial_split_odd (m : ℕ) :
    c11_primorial (2 * m + 1) = c11_primorial (m + 1) *
      ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p := by
  unfold c11_primorial
  have e1 : Finset.range (m + 1 + 1) = Finset.range (m + 2) := rfl
  have e2 : Finset.Ico (m + 1 + 1) (2 * m + 1 + 1) = Finset.Ioc (m + 1) (2 * m + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hsplit : Finset.range (2 * m + 1 + 1) =
      Finset.range (m + 1 + 1) ∪ Finset.Ico (m + 1 + 1) (2 * m + 1 + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisjF : Disjoint (Finset.filter Nat.Prime (Finset.range (m + 1 + 1)))
      (Finset.filter Nat.Prime (Finset.Ico (m + 1 + 1) (2 * m + 1 + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    obtain ⟨hm1, _⟩ := hx1
    obtain ⟨hm2, _⟩ := hx2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ico] at hm2
    omega
  rw [hsplit, Finset.filter_union, Finset.prod_union hdisjF, e1, e2]

private theorem c14_primorial_le_four_pow_aux : ∀ N : ℕ, c11_primorial N ≤ 4 ^ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N with
    | 0 => unfold c11_primorial; decide
    | 1 => unfold c11_primorial; decide
    | 2 => unfold c11_primorial; decide
    | (n + 3) =>
      by_cases hn : Nat.Prime (n + 3)
      · have hmod : n + 3 = 2 * ((n + 3) / 2) + 1 ∨ n + 3 = 2 * ((n + 3) / 2) := by omega
        rcases hmod with hodd | heven
        · have hprod_dvd := c13_primorial_Ioc_dvd_choose ((n + 3) / 2) (by omega)
          have hchoose_le := c13_choose_two_mul_add_one_le ((n + 3) / 2)
          have hsplit := c14_primorial_split_odd ((n + 3) / 2)
          have hrewrite : 2 * ((n + 3) / 2) + 1 = n + 3 := by omega
          rw [hrewrite] at hsplit hprod_dvd hchoose_le
          have hle_mid : c11_primorial ((n + 3) / 2 + 1) ≤ 4 ^ ((n + 3) / 2 + 1) :=
            ih _ (by omega)
          have hpos : 0 < (n + 3).choose ((n + 3) / 2) :=
            Nat.choose_pos (by omega)
          have hprod_le : ∏ p ∈ (Finset.Ioc ((n + 3) / 2 + 1) (n + 3)).filter Nat.Prime, p
              ≤ 4 ^ ((n + 3) / 2) := le_trans (Nat.le_of_dvd hpos hprod_dvd) hchoose_le
          calc c11_primorial (n + 3)
              = c11_primorial ((n + 3) / 2 + 1) *
                ∏ p ∈ (Finset.Ioc ((n + 3) / 2 + 1) (n + 3)).filter Nat.Prime, p :=
                hsplit
            _ ≤ 4 ^ ((n + 3) / 2 + 1) * 4 ^ ((n + 3) / 2) :=
                Nat.mul_le_mul hle_mid hprod_le
            _ = 4 ^ (n + 3) := by
                rw [← pow_add]
                congr 1
                omega
        · exfalso
          have h2dvd : 2 ∣ n + 3 := ⟨(n + 3) / 2, heven⟩
          have heq : 2 = n + 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp h2dvd
          omega
      · have hprev : c11_primorial (n + 3) = c11_primorial (n + 2) :=
          c14_primorial_eq_of_not_prime (n + 2) (by simpa using hn)
        have hle : c11_primorial (n + 2) ≤ 4 ^ (n + 2) := ih _ (by omega)
        calc c11_primorial (n + 3) = c11_primorial (n + 2) := hprev
          _ ≤ 4 ^ (n + 2) := hle
          _ ≤ 4 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem c14_primorial_le_four_pow (N : ℕ) : c11_primorial N ≤ 4 ^ N :=
  c14_primorial_le_four_pow_aux N

private lemma c21_two_mul_card_le (i : ℕ) :
    2 * ((Finset.range i).filter Nat.Prime).card ≤ i := by
  by_cases hsmall : i ≤ 2
  · interval_cases i <;> decide
  · have h2lt : 2 < i := by omega
    have hmaps : ∀ a ∈ (Finset.range i).filter Nat.Prime,
        (if a = 2 then (0 : ℕ) else (a - 1) / 2) ∈ Finset.range (i / 2) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨hai, hprime⟩ := ha
      rw [Finset.mem_range] at hai ⊢
      have h1 : 1 < a := hprime.one_lt
      by_cases ha2 : a = 2
      · simp [ha2]
        omega
      · simp [ha2]
        omega
    have hinj : Set.InjOn (fun p => if p = 2 then (0 : ℕ) else (p - 1) / 2)
        ↑((Finset.range i).filter Nat.Prime) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      obtain ⟨hai, hpa⟩ := ha
      obtain ⟨hbi, hpb⟩ := hb
      rw [Finset.mem_range] at hai hbi
      have ha1 : 1 < a := hpa.one_lt
      have hb1 : 1 < b := hpb.one_lt
      by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2
      · subst ha2
        subst hb2
        rfl
      · subst ha2
        simp [hb2] at hab
        obtain ⟨ka, hka⟩ := hpb.odd_of_ne_two hb2
        omega
      · subst hb2
        simp [ha2] at hab
        obtain ⟨ka, hka⟩ := hpa.odd_of_ne_two ha2
        omega
      · simp only [ha2, hb2, ite_false] at hab
        obtain ⟨ka, hka⟩ := hpa.odd_of_ne_two ha2
        obtain ⟨kb, hkb⟩ := hpb.odd_of_ne_two hb2
        have e1 : (a - 1) / 2 = ka := by omega
        have e2 : (b - 1) / 2 = kb := by omega
        omega
    have hle : ((Finset.range i).filter Nat.Prime).card ≤
        (Finset.range (i / 2)).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_range] at hle
    omega

private lemma c21_pow_mul_desc_le (n j i : ℕ) (hji : j ≤ n) :
    n ^ i * j.descFactorial i ≤ j ^ i * n.descFactorial i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hterm : n * (j - k) ≤ j * (n - k) := by
      by_cases hk : k ≤ j
      · have hkn : k ≤ n := le_trans hk hji
        have e1 : n * (j - k) + n * k = n * j := by
          rw [← mul_add, Nat.sub_add_cancel hk]
        have e2 : j * (n - k) + j * k = j * n := by
          rw [← mul_add, Nat.sub_add_cancel hkn]
        have heq : n * j = j * n := Nat.mul_comm _ _
        have hmul : j * k ≤ n * k := Nat.mul_le_mul_right k hji
        omega
      · have hj0 : j - k = 0 := Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge hk))
        rw [hj0, Nat.mul_zero]
        exact Nat.zero_le _
    rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have eL : n ^ k * n * ((j - k) * j.descFactorial k) =
        (n ^ k * j.descFactorial k) * (n * (j - k)) := by ring
    have eR : j ^ k * j * ((n - k) * n.descFactorial k) =
        (j ^ k * n.descFactorial k) * (j * (n - k)) := by ring
    rw [eL, eR]
    exact Nat.mul_le_mul ih hterm

private lemma c22_large_contra (n i j c : ℕ) (hi : 1 ≤ i)
    (hsq : j ^ 2 < n) (hc : 2 * c ≤ i) (hCj : 0 < j.choose i)
    (hlow : n ^ i * j.choose i ≤ j ^ i * n.choose i)
    (hb : n.choose i ≤ n ^ c * j.choose i) : False := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < n ^ i := pow_pos (by omega) i
  have hR : j ^ i * n.choose i ≤ j ^ i * (n ^ c * j.choose i) :=
    Nat.mul_le_mul_left _ hb
  have h1 : n ^ i * j.choose i ≤ j ^ i * (n ^ c * j.choose i) :=
    le_trans hlow hR
  have heq : j ^ i * (n ^ c * j.choose i) = (j ^ i * n ^ c) * j.choose i := by
    ring
  have h1' : n ^ i * j.choose i ≤ (j ^ i * n ^ c) * j.choose i := by
    rwa [heq] at h1
  have h2 : n ^ i ≤ j ^ i * n ^ c :=
    Nat.le_of_mul_le_mul_right h1' hCj
  have hsq2 : (n ^ i) ^ 2 ≤ (j ^ i * n ^ c) ^ 2 :=
    Nat.pow_le_pow_left h2 2
  have hL : (n ^ i) ^ 2 = n ^ (i * 2) := by
    rw [pow_mul]
  have hR2 : (j ^ i * n ^ c) ^ 2 = j ^ (i * 2) * n ^ (c * 2) := by
    rw [mul_pow, pow_mul, pow_mul]
  have hpow : n ^ (c * 2) ≤ n ^ i :=
    Nat.pow_le_pow_right hn1 (by omega)
  have hmono : j ^ (i * 2) * n ^ (c * 2) ≤ j ^ (i * 2) * n ^ i :=
    Nat.mul_le_mul_left _ hpow
  have hsq2' : n ^ (i * 2) ≤ j ^ (i * 2) * n ^ (c * 2) := by
    rw [← hL, ← hR2]
    exact hsq2
  have h3 : n ^ (i * 2) ≤ j ^ (i * 2) * n ^ i :=
    le_trans hsq2' hmono
  have e1 : n ^ (i * 2) = n ^ i * n ^ i := by
    rw [pow_mul, pow_two]
  have h4 : n ^ i * n ^ i ≤ j ^ (i * 2) * n ^ i := by
    rw [← e1]
    exact h3
  have h5 : n ^ i ≤ j ^ (i * 2) :=
    Nat.le_of_mul_le_mul_right h4 hnpos
  have e2 : j ^ (i * 2) = (j ^ 2) ^ i := by
    rw [mul_comm i 2, pow_mul]
  have h5' : n ^ i ≤ (j ^ 2) ^ i := by
    rwa [e2] at h5
  have hlt : (j ^ 2) ^ i < n ^ i :=
    pow_lt_pow_left₀ hsq (Nat.zero_le _) (by omega)
  exact lt_irrefl _ (lt_of_le_of_lt h5' hlt)

private lemma c24_pow_mul_choose_le (n j i : ℕ) (hjn : j ≤ n) :
    n ^ i * j.choose i ≤ j ^ i * n.choose i := by
  have hfact : 0 < i.factorial := Nat.factorial_pos i
  have hdesc := c21_pow_mul_desc_le n j i hjn
  have e1 : j.descFactorial i = i.factorial * j.choose i :=
    Nat.descFactorial_eq_factorial_mul_choose j i
  have e2 : n.descFactorial i = i.factorial * n.choose i :=
    Nat.descFactorial_eq_factorial_mul_choose n i
  rw [e1, e2] at hdesc
  have h1 : i.factorial * (n ^ i * j.choose i) ≤ i.factorial * (j ^ i * n.choose i) := by
    calc i.factorial * (n ^ i * j.choose i)
        = n ^ i * (i.factorial * j.choose i) := by ring
      _ ≤ j ^ i * (i.factorial * n.choose i) := hdesc
      _ = i.factorial * (j ^ i * n.choose i) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hfact

private lemma c30_roughPart_dvd_choose (n i j : ℕ) (_hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j)) :
    c8_roughPart (n.choose i) i ∣ j.choose i := by
  unfold c8_roughPart
  have hprod : ∀ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ p ^ (n.choose i).factorization p ∣ j.choose i) →
      (∏ p ∈ s, p ^ (n.choose i).factorization p) ∣ j.choose i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
        (hs a (Finset.mem_insert_self a s)).2
        (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)))
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have haP : Nat.Prime a := (hs a (Finset.mem_insert_self a s)).1
      have hqP : Nat.Prime q := (hs q (Finset.mem_insert_of_mem hq)).1
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes haP hqP).mpr hne)
  refine hprod _ (fun p hp_mem => ?_)
  rcases Finset.mem_filter.mp hp_mem with ⟨hp_pf, hip⟩
  rcases Nat.mem_primeFactors.mp hp_pf with ⟨hp, hdvd, _⟩
  refine ⟨hp, ?_⟩
  have hle : (n.choose i).factorization p ≤ (j.choose i).factorization p :=
    c10_factorization_le_of_no_gcd n i j p (le_of_lt hij) (by omega) hp hip hdvd (hno p hp hip)
  exact dvd_trans (Nat.pow_dvd_pow p hle) (Nat.ordProj_dvd (j.choose i) p)

private lemma c30_two_mul_primeCountLt_le (i : ℕ) : 2 * c6_primeCountLt i ≤ i := by
  unfold c6_primeCountLt
  exact c21_two_mul_card_le i

private theorem c30_erdos699_large_n (n i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hsq : j ^ 2 < n) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno
  have hno' : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j) :=
    fun p hp hip hdvd => hno ⟨p, hp, hip, hdvd⟩
  have hdvd : c8_roughPart (n.choose i) i ∣ j.choose i :=
    c30_roughPart_dvd_choose n i j hi hij hjn hno'
  have h1 : n.choose i ≤ j.choose i * c6_smoothPart (n.choose i) i :=
    c10_choose_le_smooth_mul n i j (by omega) (le_of_lt hij) hdvd
  have h2 : c6_smoothPart (n.choose i) i ≤ n ^ c6_primeCountLt i :=
    c10_smoothPart_le_pow_primeCount n i (by omega) (by omega)
  have h3 : n.choose i ≤ n ^ c6_primeCountLt i * j.choose i := by
    calc n.choose i
        ≤ j.choose i * c6_smoothPart (n.choose i) i := h1
      _ ≤ j.choose i * n ^ c6_primeCountLt i := Nat.mul_le_mul_left _ h2
      _ = n ^ c6_primeCountLt i * j.choose i := Nat.mul_comm _ _
  exact c22_large_contra n i j (c6_primeCountLt i) hi hsq
    (c30_two_mul_primeCountLt_le i)
    (Nat.choose_pos (le_of_lt hij))
    (c24_pow_mul_choose_le n j i (by omega))
    h3

private lemma c31_pow_card_filter_gt_le_four_pow (i B : ℕ) :
    B ^ ((Finset.range (i + 1)).filter (fun p => Nat.Prime p ∧ B < p)).card ≤ 4 ^ i := by
  let S := (Finset.range (i + 1)).filter (fun p => Nat.Prime p ∧ B < p)
  have hsub : S ⊆ (Finset.range (i + 1)).filter Nat.Prime := by
    intro p hp
    simp only [S, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  calc B ^ S.card
      = ∏ _p ∈ S, B := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (fun p hp => by
        simp only [S, Finset.mem_filter] at hp; omega)
    _ ≤ ∏ p ∈ (Finset.range (i + 1)).filter Nat.Prime, p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => by
          simp only [Finset.mem_filter] at hp; exact hp.2.one_le)
    _ ≤ 4 ^ i := c14_primorial_le_four_pow i

private lemma c31_chebyshev_primeCountLt_bound (i t : ℕ) :
    t * c6_primeCountLt i ≤ 2 * i + t * c6_primeCountLt (2 ^ t + 1) := by
  let S_hi := (Finset.range (i + 1)).filter (fun p => Nat.Prime p ∧ 2 ^ t < p)
  have hsub : (Finset.range i).filter Nat.Prime ⊆
      (Finset.range (2 ^ t + 1)).filter Nat.Prime ∪ S_hi := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    by_cases hle : p ≤ 2 ^ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.2⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.2, by omega⟩)
  have hcard : c6_primeCountLt i ≤ c6_primeCountLt (2 ^ t + 1) + S_hi.card := by
    unfold c6_primeCountLt
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hpow : 2 ^ (t * S_hi.card) ≤ 2 ^ (2 * i) := by
    calc 2 ^ (t * S_hi.card)
        = (2 ^ t) ^ S_hi.card := pow_mul 2 t S_hi.card
      _ ≤ 4 ^ i := c31_pow_card_filter_gt_le_four_pow i (2 ^ t)
      _ = (2 ^ 2) ^ i := by norm_num
      _ = 2 ^ (2 * i) := (pow_mul 2 2 i).symm
  have hhi : t * S_hi.card ≤ 2 * i :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hmul : t * c6_primeCountLt i ≤ t * (c6_primeCountLt (2 ^ t + 1) + S_hi.card) :=
    Nat.mul_le_mul_left t hcard
  rw [Nat.mul_add] at hmul
  omega

private def c31_primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

private def c32_hanson (k : ℕ) : ℕ :=
  (42 * k).choose (21 * k) * (21 * k).choose (14 * k) * (7 * k).choose k

private lemma c32_hanson_le (k : ℕ) :
    c32_hanson k ≤ (2 ^ 22 * 3 ^ 15 * 7 ^ 7) ^ k := by
  have h1 : (42 * k).choose (21 * k) ≤ 2 ^ (42 * k) := by
    have hs := Nat.sum_range_choose (42 * k)
    have hmem : 21 * k ∈ Finset.range (42 * k + 1) := by
      rw [Finset.mem_range]
      omega
    calc
      (42 * k).choose (21 * k) ≤ ∑ m ∈ Finset.range (42 * k + 1), (42 * k).choose m :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ (42 * k) := hs
  have h2 : 2 ^ (14 * k) * (21 * k).choose (14 * k) ≤ 3 ^ (21 * k) := by
    have hs : (2 + 1 : ℕ) ^ (21 * k) =
        ∑ m ∈ Finset.range (21 * k + 1), 2 ^ m * 1 ^ (21 * k - m) * (21 * k).choose m :=
      add_pow 2 1 (21 * k)
    have hmem : 14 * k ∈ Finset.range (21 * k + 1) := by
      rw [Finset.mem_range]
      omega
    have hle := Finset.single_le_sum
      (f := fun m => 2 ^ m * 1 ^ (21 * k - m) * (21 * k).choose m)
      (fun _ _ => Nat.zero_le _) hmem
    rw [one_pow, mul_one] at hle
    exact hle.trans hs.symm.le
  have h3 : 6 ^ (6 * k) * (7 * k).choose k ≤ 7 ^ (7 * k) := by
    have hs : (1 + 6 : ℕ) ^ (7 * k) =
        ∑ m ∈ Finset.range (7 * k + 1), 1 ^ m * 6 ^ (7 * k - m) * (7 * k).choose m :=
      add_pow 1 6 (7 * k)
    have hmem : k ∈ Finset.range (7 * k + 1) := by
      rw [Finset.mem_range]
      omega
    have hle := Finset.single_le_sum
      (f := fun m => 1 ^ m * 6 ^ (7 * k - m) * (7 * k).choose m)
      (fun _ _ => Nat.zero_le _) hmem
    have hsub : 7 * k - k = 6 * k := by omega
    rw [one_pow, one_mul, hsub] at hle
    exact hle.trans hs.symm.le
  have hmul :
      (2 ^ (14 * k) * 6 ^ (6 * k)) * c32_hanson k ≤
        (2 ^ (14 * k) * 6 ^ (6 * k)) * (2 ^ 22 * 3 ^ 15 * 7 ^ 7) ^ k := by
    have hprod :
        ((42 * k).choose (21 * k)) *
          (2 ^ (14 * k) * (21 * k).choose (14 * k)) *
          (6 ^ (6 * k) * (7 * k).choose k) ≤
        2 ^ (42 * k) * 3 ^ (21 * k) * 7 ^ (7 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hlhs :
        (2 ^ (14 * k) * 6 ^ (6 * k)) * c32_hanson k =
          ((42 * k).choose (21 * k)) *
            (2 ^ (14 * k) * (21 * k).choose (14 * k)) *
            (6 ^ (6 * k) * (7 * k).choose k) := by
      unfold c32_hanson
      ring
    have hrhs :
        2 ^ (42 * k) * 3 ^ (21 * k) * 7 ^ (7 * k) =
          (2 ^ (14 * k) * 6 ^ (6 * k)) * (2 ^ 22 * 3 ^ 15 * 7 ^ 7) ^ k := by
      have h6 : (6 : ℕ) ^ (6 * k) = 2 ^ (6 * k) * 3 ^ (6 * k) := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
      rw [h6, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h2eq : 2 ^ (42 * k) = 2 ^ (14 * k) * 2 ^ (6 * k) * 2 ^ (22 * k) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have h3eq : 3 ^ (21 * k) = 3 ^ (6 * k) * 3 ^ (15 * k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2eq, h3eq]
      ring
    rw [hlhs, ← hrhs]
    exact hprod
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma c32_hanson_mul_factorials (k : ℕ) :
    c32_hanson k * (21 * k).factorial * (14 * k).factorial * (6 * k).factorial * k.factorial =
      (42 * k).factorial := by
  have h1 : (42 * k).choose (21 * k) * (21 * k).factorial * (21 * k).factorial = (42 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 21 * k ≤ 42 * k by omega)
    rw [show 42 * k - 21 * k = 21 * k by omega] at h
    exact h
  have h2 : (21 * k).choose (14 * k) * (14 * k).factorial * (7 * k).factorial = (21 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 14 * k ≤ 21 * k by omega)
    rw [show 21 * k - 14 * k = 7 * k by omega] at h
    exact h
  have h3 : (7 * k).choose k * k.factorial * (6 * k).factorial = (7 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 7 * k by omega)
    rw [show 7 * k - k = 6 * k by omega] at h
    exact h
  unfold c32_hanson
  calc
    (42 * k).choose (21 * k) * (21 * k).choose (14 * k) * (7 * k).choose k *
        (21 * k).factorial * (14 * k).factorial * (6 * k).factorial * k.factorial
      = (42 * k).choose (21 * k) * (21 * k).factorial *
          ((21 * k).choose (14 * k) * (14 * k).factorial *
            ((7 * k).choose k * k.factorial * (6 * k).factorial)) := by ring
    _ = (42 * k).choose (21 * k) * (21 * k).factorial *
          ((21 * k).choose (14 * k) * (14 * k).factorial * (7 * k).factorial) := by rw [h3]
    _ = (42 * k).choose (21 * k) * (21 * k).factorial * (21 * k).factorial := by rw [h2]
    _ = (42 * k).factorial := h1

private lemma c32_prime_dvd_hanson (k p : ℕ) (hp : Nat.Prime p) (hkp : k < p) (hp42 : p ≤ 42 * k) :
    p ∣ c32_hanson k := by
  have hkpos : 0 < k := by
    have := hp.two_le
    omega
  have hne_hanson : c32_hanson k ≠ 0 := by
    unfold c32_hanson
    have h1 : 0 < (42 * k).choose (21 * k) := Nat.choose_pos (by omega)
    have h2 : 0 < (21 * k).choose (14 * k) := Nat.choose_pos (by omega)
    have h3 : 0 < (7 * k).choose k := Nat.choose_pos (by omega)
    positivity
  have : Fact p.Prime := ⟨hp⟩
  have hfac := c32_hanson_mul_factorials k
  have hval := congrArg (padicValNat p) hfac
  have hf1 : (21 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hf2 : (14 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hf3 : (6 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hf4 : k.factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [padicValNat.mul (by positivity) hf4,
      padicValNat.mul (by positivity) hf3,
      padicValNat.mul (by positivity) hf2,
      padicValNat.mul hne_hanson hf1] at hval
  set b := Nat.log p (42 * k) + 1
  have hb42 : Nat.log p (42 * k) < b := Nat.lt_succ_self _
  have hb21 : Nat.log p (21 * k) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb42
  have hb14 : Nat.log p (14 * k) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb42
  have hb6 : Nat.log p (6 * k) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb42
  have hbk : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb42
  rw [padicValNat_factorial hb42, padicValNat_factorial hb21,
      padicValNat_factorial hb14, padicValNat_factorial hb6,
      padicValNat_factorial hbk] at hval
  have hsum_le : ∀ r ∈ Finset.Ico 1 b,
      21 * k / p ^ r + 14 * k / p ^ r + 6 * k / p ^ r + k / p ^ r ≤ 42 * k / p ^ r := by
    intro r _
    have hd : 0 < p ^ r := pow_pos hp.pos r
    rw [Nat.le_div_iff_mul_le hd]
    have h1 := Nat.div_mul_le_self (21 * k) (p ^ r)
    have h2 := Nat.div_mul_le_self (14 * k) (p ^ r)
    have h3 := Nat.div_mul_le_self (6 * k) (p ^ r)
    have h4 := Nat.div_mul_le_self k (p ^ r)
    nlinarith
  have h1mem : 1 ∈ Finset.Ico 1 b := by
    rw [Finset.mem_Ico]
    have hlog1 : 1 ≤ Nat.log p (42 * k) := by
      rw [Nat.le_log_iff_pow_le hp.one_lt (by omega), pow_one]
      exact hp42
    omega
  have h1lt : 21 * k / p ^ 1 + 14 * k / p ^ 1 + 6 * k / p ^ 1 + k / p ^ 1 < 42 * k / p ^ 1 := by
    rw [pow_one]
    have hk0 : k / p = 0 := Nat.div_eq_of_lt hkp
    have hQpos : 1 ≤ 42 * k / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
    have ha : 2 * (21 * k / p) ≤ 42 * k / p := by
      rw [Nat.le_div_iff_mul_le hp.pos]
      have := Nat.div_mul_le_self (21 * k) p
      nlinarith
    have hb' : 3 * (14 * k / p) ≤ 42 * k / p := by
      rw [Nat.le_div_iff_mul_le hp.pos]
      have := Nat.div_mul_le_self (14 * k) p
      nlinarith
    have hc : 7 * (6 * k / p) ≤ 42 * k / p := by
      rw [Nat.le_div_iff_mul_le hp.pos]
      have := Nat.div_mul_le_self (6 * k) p
      nlinarith
    omega
  have hstrict :
      ∑ r ∈ Finset.Ico 1 b, (21 * k / p ^ r + 14 * k / p ^ r + 6 * k / p ^ r + k / p ^ r) <
      ∑ r ∈ Finset.Ico 1 b, (42 * k / p ^ r) :=
    Finset.sum_lt_sum hsum_le ⟨1, h1mem, h1lt⟩
  simp only [Finset.sum_add_distrib] at hstrict
  have hpos : 0 < padicValNat p (c32_hanson k) := by omega
  by_contra hndvd
  have hzero : padicValNat p (c32_hanson k) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  omega

private lemma c32_prod_primes_dvd (s : Finset ℕ) (m : ℕ)
    (hprime : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hprime a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ m := ih
      (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
      (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime : Nat.Prime p := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).2 hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma c32_primorial_le_hanson_step (k : ℕ) :
    c31_primorial (42 * k) ≤ c31_primorial k * (2 ^ 22 * 3 ^ 15 * 7 ^ 7) ^ k := by
  have hne : c32_hanson k ≠ 0 := by
    unfold c32_hanson
    have h1 : 0 < (42 * k).choose (21 * k) := Nat.choose_pos (by omega)
    have h2 : 0 < (21 * k).choose (14 * k) := Nat.choose_pos (by omega)
    have h3 : 0 < (7 * k).choose k := Nat.choose_pos (by omega)
    positivity
  have hsplit :
      c31_primorial (42 * k) =
        c31_primorial k * ∏ p ∈ (Finset.Ioc k (42 * k)).filter Nat.Prime, p := by
    unfold c31_primorial
    have hdisj : Disjoint ((Finset.range (k + 1)).filter Nat.Prime)
        ((Finset.Ioc k (42 * k)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter, Finset.mem_range] at hp1
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
      omega
    rw [← Finset.prod_union hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hk : p ≤ k
      · left; exact ⟨by omega, h2⟩
      · right; exact ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
  have hdvd : (∏ p ∈ (Finset.Ioc k (42 * k)).filter Nat.Prime, p) ∣ c32_hanson k := by
    apply c32_prod_primes_dvd
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact hp.2
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact c32_prime_dvd_hanson k p hp.2 hp.1.1 hp.1.2
  have hle_prod : (∏ p ∈ (Finset.Ioc k (42 * k)).filter Nat.Prime, p) ≤ c32_hanson k :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  rw [hsplit]
  exact Nat.mul_le_mul_left _ (hle_prod.trans (c32_hanson_le k))

private lemma c32_primorial_le_hanson (n : ℕ) :
    20 ^ n * c31_primorial n ≤ 2 ^ 2168 * 61 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 5418
    · have h4 : c31_primorial n ≤ 4 ^ n := c14_primorial_le_four_pow n
      have h80 : 20 ^ n * c31_primorial n ≤ 80 ^ n := by
        calc
          20 ^ n * c31_primorial n ≤ 20 ^ n * 4 ^ n := Nat.mul_le_mul_left _ h4
          _ = (20 * 4) ^ n := by rw [← mul_pow]
          _ = 80 ^ n := by norm_num
      have hbase : 80 ^ 10 ≤ 2 ^ 4 * 61 ^ 10 := by norm_num
      have hpow_m : ∀ m : ℕ, 80 ^ (10 * m) ≤ 2 ^ (4 * m) * 61 ^ (10 * m) := by
        intro m
        calc
          80 ^ (10 * m) = (80 ^ 10) ^ m := by rw [pow_mul]
          _ ≤ (2 ^ 4 * 61 ^ 10) ^ m := Nat.pow_le_pow_left hbase m
          _ = 2 ^ (4 * m) * 61 ^ (10 * m) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      have h5420 : 80 ^ 5420 ≤ 2 ^ 2168 * 61 ^ 5420 := by
        simpa only [show 10 * 542 = 5420 by norm_num, show 4 * 542 = 2168 by norm_num] using
          hpow_m 542
      have hmul : 80 ^ n * 61 ^ (5420 - n) ≤ 2 ^ 2168 * 61 ^ n * 61 ^ (5420 - n) := by
        calc
          80 ^ n * 61 ^ (5420 - n) ≤ 80 ^ n * 80 ^ (5420 - n) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
          _ = 80 ^ 5420 := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ ≤ 2 ^ 2168 * 61 ^ 5420 := h5420
          _ = 2 ^ 2168 * 61 ^ n * 61 ^ (5420 - n) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      exact h80.trans (Nat.le_of_mul_le_mul_right hmul (by positivity))
    · set k := (n + 41) / 42
      have hk_ge : 130 ≤ k := by omega
      have hk_lt : k < n := by omega
      have hn_le : n ≤ 42 * k := by omega
      have h42_le : 42 * k ≤ n + 41 := by omega
      have hprim_mono : c31_primorial n ≤ c31_primorial (42 * k) := by
        unfold c31_primorial
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
        · intro p hp _
          rw [Finset.mem_filter] at hp
          exact hp.2.one_lt.le
      have hstep := c32_primorial_le_hanson_step k
      have hih := ih k hk_lt
      set B := 2 ^ 22 * 3 ^ 15 * 7 ^ 7
      set a := 20 ^ 41
      set u := a * B
      set v := 61 ^ 41
      have hc1 : 40 * u ^ 10 ≤ v ^ 10 := by
        dsimp only [u, a, B, v]; norm_num
      have hc2 : v ≤ a * 40 ^ 13 := by
        dsimp only [v, a]; norm_num
      have hB_le : u ≤ v := by
        have h10 : u ^ 10 ≤ v ^ 10 := (Nat.le_mul_of_pos_left _ (by norm_num)).trans hc1
        by_contra hgt
        have hlt : v < u := lt_of_not_ge hgt
        have := Nat.pow_lt_pow_left hlt (by norm_num : 10 ≠ 0)
        omega
      have hk_key : v * u ^ k ≤ a * v ^ k := by
        have hk_eq : k = 130 + (k - 130) := by omega
        rw [hk_eq, pow_add, pow_add]
        have h130 : 40 ^ 13 * u ^ 130 = (40 * u ^ 10) ^ 13 := by
          calc
            40 ^ 13 * u ^ 130 = 40 ^ 13 * (u ^ 10) ^ 13 := by rw [← pow_mul]
            _ = (40 * u ^ 10) ^ 13 := by rw [← mul_pow]
        have hv130 : (v ^ 10) ^ 13 = v ^ 130 := by
          rw [← pow_mul]
        calc
          v * (u ^ 130 * u ^ (k - 130))
            ≤ (a * 40 ^ 13) * (u ^ 130 * v ^ (k - 130)) := by
              apply Nat.mul_le_mul hc2
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB_le _)
          _ = a * (40 ^ 13 * u ^ 130) * v ^ (k - 130) := by ring
          _ = a * (40 * u ^ 10) ^ 13 * v ^ (k - 130) := by rw [h130]
          _ ≤ a * (v ^ 10) ^ 13 * v ^ (k - 130) := by
              apply Nat.mul_le_mul_right
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc1 13)
          _ = a * v ^ 130 * v ^ (k - 130) := by rw [hv130]
          _ = a * (v ^ 130 * v ^ (k - 130)) := by ring
      set d := n + 41 - 42 * k
      have hrat : 20 ^ (n - k) * B ^ k ≤ 61 ^ (n - k) := by
        have hmul' :
            (a * v) * (20 ^ (n - k) * B ^ k) ≤ (a * v) * 61 ^ (n - k) := by
          have h20k : 20 ^ (41 * k) * B ^ k = u ^ k := by
            dsimp only [u, a]
            calc
              20 ^ (41 * k) * B ^ k = (20 ^ 41) ^ k * B ^ k := by rw [pow_mul]
              _ = (20 ^ 41 * B) ^ k := by rw [← mul_pow]
          have h61k : v ^ k = 61 ^ (41 * k) := by
            dsimp only [v]; rw [← pow_mul]
          have h20a : a * 20 ^ (n - k) = 20 ^ (41 * k) * 20 ^ d := by
            dsimp only [a]; rw [← pow_add, ← pow_add]; congr 1; omega
          have h61v : v * 61 ^ (n - k) = 61 ^ (41 * k) * 61 ^ d := by
            dsimp only [v]; rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            (a * v) * (20 ^ (n - k) * B ^ k)
              = v * ((a * 20 ^ (n - k)) * B ^ k) := by ring
            _ = v * ((20 ^ (41 * k) * 20 ^ d) * B ^ k) := by rw [h20a]
            _ = 20 ^ d * (v * (20 ^ (41 * k) * B ^ k)) := by ring
            _ = 20 ^ d * (v * u ^ k) := by rw [h20k]
            _ ≤ 20 ^ d * (a * v ^ k) := Nat.mul_le_mul_left _ hk_key
            _ ≤ 61 ^ d * (a * v ^ k) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) d)
            _ = a * (v ^ k * 61 ^ d) := by ring
            _ = a * (61 ^ (41 * k) * 61 ^ d) := by rw [h61k]
            _ = a * (v * 61 ^ (n - k)) := by rw [← h61v]
            _ = (a * v) * 61 ^ (n - k) := by ring
        exact Nat.le_of_mul_le_mul_left hmul' (by positivity)
      have hfinal_aux : ∀ C : ℕ, 20 ^ k * c31_primorial k ≤ C * 61 ^ k →
          20 ^ k * (20 ^ n * c31_primorial n) ≤ 20 ^ k * (C * 61 ^ n) := by
        intro C hihC
        have hn_eq : n = k + (n - k) := by omega
        have h20n : 20 ^ n = 20 ^ k * 20 ^ (n - k) := by
          conv_lhs => rw [hn_eq, pow_add]
        have h61n : 61 ^ n = 61 ^ k * 61 ^ (n - k) := by
          conv_lhs => rw [hn_eq, pow_add]
        calc
          20 ^ k * (20 ^ n * c31_primorial n)
            ≤ 20 ^ k * (20 ^ n * (c31_primorial k * B ^ k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hprim_mono.trans hstep))
          _ = (20 ^ k * c31_primorial k) * (20 ^ n * B ^ k) := by ring
          _ ≤ (C * 61 ^ k) * (20 ^ n * B ^ k) := Nat.mul_le_mul_right _ hihC
          _ = (C * 61 ^ k) * ((20 ^ k * 20 ^ (n - k)) * B ^ k) := by rw [h20n]
          _ = C * 20 ^ k * 61 ^ k * (20 ^ (n - k) * B ^ k) := by ring
          _ ≤ C * 20 ^ k * 61 ^ k * 61 ^ (n - k) := Nat.mul_le_mul_left _ hrat
          _ = 20 ^ k * (C * (61 ^ k * 61 ^ (n - k))) := by ring
          _ = 20 ^ k * (C * 61 ^ n) := by rw [← h61n]
      exact Nat.le_of_mul_le_mul_left (hfinal_aux (2 ^ 2168) hih) (by positivity)

private lemma c32_choose_succ_left_mul (m i : ℕ) (him : i ≤ m) :
    (m + 1).choose i * (m + 1 - i) = m.choose i * (m + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial him
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ m + 1 by omega)
  have hsub : m + 1 - i = (m - i) + 1 := by omega
  have hfac_sub : (m + 1 - i).factorial = (m + 1 - i) * (m - i).factorial := by
    rw [hsub, Nat.factorial_succ]
  have hmul :
      ((m + 1).choose i * (m + 1 - i)) * (i.factorial * (m - i).factorial) =
        (m.choose i * (m + 1)) * (i.factorial * (m - i).factorial) := by
    calc
      ((m + 1).choose i * (m + 1 - i)) * (i.factorial * (m - i).factorial)
        = (m + 1).choose i * i.factorial * ((m + 1 - i) * (m - i).factorial) := by ring
      _ = (m + 1).choose i * i.factorial * (m + 1 - i).factorial := by rw [← hfac_sub]
      _ = (m + 1).factorial := h2
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ = (m + 1) * (m.choose i * i.factorial * (m - i).factorial) := by rw [← h1]
      _ = (m.choose i * (m + 1)) * (i.factorial * (m - i).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul

private lemma c32_max_term_four_i (i m : ℕ) (hm : m ≤ 4 * i) :
    3 ^ (4 * i - m) * (4 * i).choose m ≤ 3 ^ (3 * i) * (4 * i).choose i := by
  set a : ℕ → ℕ := fun r => 3 ^ (4 * i - r) * (4 * i).choose r
  have hstep : ∀ r, r < 4 * i → 3 * (r + 1) * a (r + 1) = (4 * i - r) * a r := by
    intro r hr
    dsimp only [a]
    have hpow : 3 ^ (4 * i - r) = 3 * 3 ^ (4 * i - (r + 1)) := by
      have : 4 * i - r = (4 * i - (r + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    have hch := Nat.choose_succ_right_eq (4 * i) r
    calc
      3 * (r + 1) * (3 ^ (4 * i - (r + 1)) * (4 * i).choose (r + 1))
        = 3 * 3 ^ (4 * i - (r + 1)) * ((4 * i).choose (r + 1) * (r + 1)) := by ring
      _ = 3 ^ (4 * i - r) * ((4 * i).choose r * (4 * i - r)) := by rw [← hpow, hch]
      _ = (4 * i - r) * (3 ^ (4 * i - r) * (4 * i).choose r) := by ring
  have hinc : ∀ r, r < i → a r ≤ a (r + 1) := by
    intro r hr
    have hs := hstep r (by omega)
    have hcmp : 3 * (r + 1) ≤ 4 * i - r := by omega
    have hpos : 0 < 3 * (r + 1) := by omega
    nlinarith
  have hdec : ∀ r, i ≤ r → r < 4 * i → a (r + 1) ≤ a r := by
    intro r hri hr
    have hs := hstep r hr
    have hcmp : 4 * i - r ≤ 3 * (r + 1) := by omega
    nlinarith
  rw [show 3 * i = 4 * i - i by omega]
  change a m ≤ a i
  by_cases hmi : m ≤ i
  · have haux : ∀ d, d ≤ i → a (i - d) ≤ a i := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hlt : i - (d + 1) < i := by omega
        have heq : i - (d + 1) + 1 = i - d := by omega
        exact (hinc (i - (d + 1)) hlt).trans (by rw [heq]; exact ih (by omega))
    have := haux (i - m) (by omega)
    rwa [Nat.sub_sub_self hmi] at this
  · have haux : ∀ d, i + d ≤ 4 * i → a (i + d) ≤ a i := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have heq : i + (d + 1) = (i + d) + 1 := by omega
        rw [heq]
        exact (hdec (i + d) (by omega) (by omega)).trans (ih (by omega))
    have := haux (m - i) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at this

private lemma c33_four_pow_four_le (i : ℕ) :
    256 ^ i ≤ (4 * i + 1) * 27 ^ i * (4 * i).choose i := by
  have hbin : (1 + 3 : ℕ) ^ (4 * i) =
      ∑ m ∈ Finset.range (4 * i + 1), 1 ^ m * 3 ^ (4 * i - m) * (4 * i).choose m :=
    add_pow 1 3 (4 * i)
  have hsum :
      ∑ m ∈ Finset.range (4 * i + 1), 1 ^ m * 3 ^ (4 * i - m) * (4 * i).choose m ≤
        ∑ _m ∈ Finset.range (4 * i + 1), 3 ^ (3 * i) * (4 * i).choose i := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hle : m ≤ 4 * i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simpa [one_pow, one_mul] using c32_max_term_four_i i m hle
  have h256 : 256 ^ i = (1 + 3 : ℕ) ^ (4 * i) := by
    rw [show (1 + 3 : ℕ) = 4 by norm_num, pow_mul]
    norm_num
  have h27 : 27 ^ i = 3 ^ (3 * i) := by
    rw [pow_mul]
    norm_num
  rw [h256, hbin, h27]
  calc ∑ m ∈ Finset.range (4 * i + 1), 1 ^ m * 3 ^ (4 * i - m) * (4 * i).choose m
      ≤ ∑ _m ∈ Finset.range (4 * i + 1), 3 ^ (3 * i) * (4 * i).choose i := hsum
    _ = (4 * i + 1) * (3 ^ (3 * i) * (4 * i).choose i) := by simp
    _ = (4 * i + 1) * 3 ^ (3 * i) * (4 * i).choose i := by ring

private lemma c33_ten_mul_primeCountLt_le (i : ℕ) (h61 : 2 ^ 61 ≤ i) :
    10 * c6_primeCountLt i ≤ i := by
  have hcheb := c31_chebyshev_primeCountLt_bound i 30
  have hsmall : 2 * c6_primeCountLt (2 ^ 30 + 1) ≤ 2 ^ 30 + 1 :=
    c30_two_mul_primeCountLt_le (2 ^ 30 + 1)
  have h30 : 30 * c6_primeCountLt (2 ^ 30 + 1) ≤ 15 * (2 ^ 30 + 1) := by omega
  have hbig : 15 * (2 ^ 30 + 1) ≤ i := by
    have hnum : 15 * (2 ^ 30 + 1) ≤ 2 ^ 61 := by norm_num
    omega
  omega

private lemma c33_eq_smooth_mul_rough (m i : ℕ) (hm : m ≠ 0) :
    m = c6_smoothPart m i * c8_roughPart m i := by
  unfold c6_smoothPart c8_roughPart
  have h1 : m.primeFactors.filter (fun p => ¬ p < i) = m.primeFactors.filter (fun p => i ≤ p) := by
    ext p; simp [not_lt]
  rw [← h1, Finset.prod_filter_mul_prod_filter_not]
  have hprod := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  exact hprod.symm

private lemma c33_pow_factorization_choose_le (n i p : ℕ) (hn : 0 < n) (hi : i ≤ n) (hp : Nat.Prime p) :
    p ^ ((n.choose i).factorization p) ≤ n := by
  have hlog : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
  have hle : (n.choose i).factorization p ≤ Nat.log p n := by
    rw [Nat.factorization_choose hp hi hlog]
    calc ((Finset.Ico 1 (Nat.log p n + 1)).filter _).card
        ≤ (Finset.Ico 1 (Nat.log p n + 1)).card := Finset.card_filter_le _ _
      _ = Nat.log p n := by simp
  exact le_trans (Nat.pow_le_pow_right hp.pos hle) (Nat.pow_log_le_self p (by omega))

private lemma c33_choose_two_mul_step_eq (i k : ℕ) (hik : i ≤ 2 * k) :
    (2 * (k + 1)).choose i * ((2 * k + 2 - i) * (2 * k + 1 - i)) =
      (2 * k).choose i * ((2 * k + 2) * (2 * k + 1)) := by
  have h1 := c32_choose_succ_left_mul (2 * k) i hik
  have h2 := c32_choose_succ_left_mul (2 * k + 1) i (by omega)
  have h2a : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  have h2b : 2 * (k + 1) - i = 2 * k + 2 - i := by omega
  rw [h2a, h2b] at h2
  calc (2 * (k + 1)).choose i * ((2 * k + 2 - i) * (2 * k + 1 - i))
      = ((2 * (k + 1)).choose i * (2 * k + 2 - i)) * (2 * k + 1 - i) := by ring
    _ = ((2 * k + 1).choose i * (2 * (k + 1))) * (2 * k + 1 - i) := by rw [h2]
    _ = ((2 * k + 1).choose i * (2 * k + 1 - i)) * (2 * k + 2) := by ring
    _ = ((2 * k).choose i * (2 * k + 1)) * (2 * k + 2) := by rw [h1]
    _ = (2 * k).choose i * ((2 * k + 2) * (2 * k + 1)) := by ring

private lemma c33_ratio_dec_step (i k : ℕ) (hik : i ≤ 2 * k + 1)
    (h : 20 * ((2 * k + 2) * (2 * k + 1)) ≤ 61 * ((2 * k + 2 - i) * (2 * k + 1 - i))) :
    20 * ((2 * (k + 1) + 2) * (2 * (k + 1) + 1)) ≤
      61 * ((2 * (k + 1) + 2 - i) * (2 * (k + 1) + 1 - i)) := by
  have hpos : 0 < (2 * k + 2) * (2 * k + 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have ha : (2 * k + 4) * (2 * k + 2 - i) ≤ (2 * k + 2) * (2 * k + 4 - i) := by
    zify [show i ≤ 2 * k + 2 by omega, show i ≤ 2 * k + 4 by omega]
    nlinarith
  have hb : (2 * k + 3) * (2 * k + 1 - i) ≤ (2 * k + 1) * (2 * k + 3 - i) := by
    zify [show i ≤ 2 * k + 1 by omega, show i ≤ 2 * k + 3 by omega]
    nlinarith
  have h1 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
  have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  rw [h1, h2]
  calc 20 * ((2 * k + 4) * (2 * k + 3)) * ((2 * k + 2) * (2 * k + 1))
      = (20 * ((2 * k + 2) * (2 * k + 1))) * ((2 * k + 4) * (2 * k + 3)) := by ring
    _ ≤ (61 * ((2 * k + 2 - i) * (2 * k + 1 - i))) * ((2 * k + 4) * (2 * k + 3)) :=
        Nat.mul_le_mul_right _ h
    _ = 61 * (((2 * k + 4) * (2 * k + 2 - i)) * ((2 * k + 3) * (2 * k + 1 - i))) := by ring
    _ ≤ 61 * (((2 * k + 2) * (2 * k + 4 - i)) * ((2 * k + 1) * (2 * k + 3 - i))) :=
        Nat.mul_le_mul_left 61 (Nat.mul_le_mul ha hb)
    _ = 61 * ((2 * k + 4 - i) * (2 * k + 3 - i)) * ((2 * k + 2) * (2 * k + 1)) := by ring

private lemma c33_ratio_dec_mono (i k m : ℕ) (hik : i ≤ 2 * k + 1) (hkm : k ≤ m)
    (h : 20 * ((2 * k + 2) * (2 * k + 1)) ≤ 61 * ((2 * k + 2 - i) * (2 * k + 1 - i))) :
    20 * ((2 * m + 2) * (2 * m + 1)) ≤ 61 * ((2 * m + 2 - i) * (2 * m + 1 - i)) := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact c33_ratio_dec_step i m (by omega) ih

private lemma c33_hanson_ratio_unimodal (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj2 : j ≤ 2 * i) :
    20 ^ i * (2 * i).choose i * 61 ^ j ≤ 20 ^ j * (2 * j).choose i * 61 ^ i ∨
      20 ^ (2 * i) * (4 * i).choose i * 61 ^ j ≤ 20 ^ j * (2 * j).choose i * 61 ^ (2 * i) := by
  by_cases hdec : 20 * ((2 * j + 2) * (2 * j + 1)) ≤ 61 * ((2 * j + 2 - i) * (2 * j + 1 - i))
  · right
    have hdown : ∀ m, j ≤ m →
        20 ^ m * (2 * m).choose i * 61 ^ j ≤ 20 ^ j * (2 * j).choose i * 61 ^ m := by
      intro m hjm
      induction m, hjm using Nat.le_induction with
      | base => exact le_refl _
      | succ m hm ih =>
        have hstep_ineq := c33_ratio_dec_mono i j m (by omega) hm hdec
        have hstep_eq := c33_choose_two_mul_step_eq i m (by omega)
        have hstep : 20 * (2 * (m + 1)).choose i ≤ 61 * (2 * m).choose i := by
          have hpos : 0 < (2 * m + 2 - i) * (2 * m + 1 - i) :=
            Nat.mul_pos (by omega) (by omega)
          refine Nat.le_of_mul_le_mul_right ?_ hpos
          calc 20 * (2 * (m + 1)).choose i * ((2 * m + 2 - i) * (2 * m + 1 - i))
              = 20 * ((2 * (m + 1)).choose i * ((2 * m + 2 - i) * (2 * m + 1 - i))) := by ring
            _ = 20 * ((2 * m).choose i * ((2 * m + 2) * (2 * m + 1))) := by rw [hstep_eq]
            _ = (2 * m).choose i * (20 * ((2 * m + 2) * (2 * m + 1))) := by ring
            _ ≤ (2 * m).choose i * (61 * ((2 * m + 2 - i) * (2 * m + 1 - i))) :=
                Nat.mul_le_mul_left _ hstep_ineq
            _ = 61 * (2 * m).choose i * ((2 * m + 2 - i) * (2 * m + 1 - i)) := by ring
        calc 20 ^ (m + 1) * (2 * (m + 1)).choose i * 61 ^ j
            = 20 ^ m * (20 * (2 * (m + 1)).choose i) * 61 ^ j := by rw [pow_succ]; ring
          _ ≤ 20 ^ m * (61 * (2 * m).choose i) * 61 ^ j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
          _ = 61 * (20 ^ m * (2 * m).choose i * 61 ^ j) := by ring
          _ ≤ 61 * (20 ^ j * (2 * j).choose i * 61 ^ m) := Nat.mul_le_mul_left 61 ih
          _ = 20 ^ j * (2 * j).choose i * 61 ^ (m + 1) := by rw [pow_succ]; ring
    have h4 : 2 * (2 * i) = 4 * i := by omega
    simpa [h4] using hdown (2 * i) hj2
  · left
    have hup : ∀ m, i ≤ m → m ≤ j →
        20 ^ i * (2 * i).choose i * 61 ^ m ≤ 20 ^ m * (2 * m).choose i * 61 ^ i := by
      intro m him hmj
      induction m, him using Nat.le_induction with
      | base => exact le_refl _
      | succ m hm ih =>
        have hih := ih (by omega)
        have hinc : 61 * ((2 * m + 2 - i) * (2 * m + 1 - i)) ≤ 20 * ((2 * m + 2) * (2 * m + 1)) := by
          by_contra hlt
          exact hdec (c33_ratio_dec_mono i m j (by omega) (by omega) (by omega))
        have hstep_eq := c33_choose_two_mul_step_eq i m (by omega)
        have hstep : 61 * (2 * m).choose i ≤ 20 * (2 * (m + 1)).choose i := by
          have hpos : 0 < (2 * m + 2 - i) * (2 * m + 1 - i) :=
            Nat.mul_pos (by omega) (by omega)
          refine Nat.le_of_mul_le_mul_right ?_ hpos
          calc 61 * (2 * m).choose i * ((2 * m + 2 - i) * (2 * m + 1 - i))
              = (2 * m).choose i * (61 * ((2 * m + 2 - i) * (2 * m + 1 - i))) := by ring
            _ ≤ (2 * m).choose i * (20 * ((2 * m + 2) * (2 * m + 1))) :=
                Nat.mul_le_mul_left _ hinc
            _ = 20 * ((2 * m).choose i * ((2 * m + 2) * (2 * m + 1))) := by ring
            _ = 20 * ((2 * (m + 1)).choose i * ((2 * m + 2 - i) * (2 * m + 1 - i))) := by
                rw [← hstep_eq]
            _ = 20 * (2 * (m + 1)).choose i * ((2 * m + 2 - i) * (2 * m + 1 - i)) := by ring
        calc 20 ^ i * (2 * i).choose i * 61 ^ (m + 1)
            = 61 * (20 ^ i * (2 * i).choose i * 61 ^ m) := by rw [pow_succ]; ring
          _ ≤ 61 * (20 ^ m * (2 * m).choose i * 61 ^ i) := Nat.mul_le_mul_left 61 hih
          _ = 20 ^ m * (61 * (2 * m).choose i) * 61 ^ i := by ring
          _ ≤ 20 ^ m * (20 * (2 * (m + 1)).choose i) * 61 ^ i :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
          _ = 20 ^ (m + 1) * (2 * (m + 1)).choose i * 61 ^ i := by rw [pow_succ]; ring
    exact hup j hij (le_refl j)

private lemma c33_four_pow_le_choose_two_mul (i : ℕ) :
    4 ^ i ≤ (2 * i + 1) * (2 * i).choose i := by
  have hbin : (1 + 1 : ℕ) ^ (2 * i) =
      ∑ m ∈ Finset.range (2 * i + 1), 1 ^ m * 1 ^ (2 * i - m) * (2 * i).choose m :=
    add_pow 1 1 (2 * i)
  have hsum :
      ∑ m ∈ Finset.range (2 * i + 1), 1 ^ m * 1 ^ (2 * i - m) * (2 * i).choose m ≤
        ∑ _m ∈ Finset.range (2 * i + 1), (2 * i).choose i := by
    refine Finset.sum_le_sum fun m _ => ?_
    simpa [one_pow, one_mul] using Nat.choose_le_middle m (2 * i)
  have h4 : 4 ^ i = (1 + 1 : ℕ) ^ (2 * i) := by
    rw [show (1 + 1 : ℕ) = 2 by norm_num, pow_mul]
    norm_num
  rw [h4, hbin]
  simpa using hsum

private lemma c33_lt_two_mul_exp_bound (r : ℕ) (hr : 61 ≤ r) :
    37 * (r + 2172 + ((3 * r + 7) / 2) * 2 ^ ((3 * r + 7) / 4)) ≤ 2 ^ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h65 : r < 65
    · interval_cases r <;> norm_num
    · have hr' : 61 ≤ r - 4 := by omega
      have hih := ih (r - 4) (by omega) hr'
      set k := r - 4 with hk_def
      have hrk : r = k + 4 := by omega
      rw [hrk]
      have hpow4 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
      have hdiv2 : (3 * (k + 4) + 7) / 2 ≤ 2 * ((3 * k + 7) / 2) := by omega
      have hdiv4 : (3 * (k + 4) + 7) / 4 = (3 * k + 7) / 4 + 3 := by omega
      have hpow3 : 2 ^ ((3 * (k + 4) + 7) / 4) = 8 * 2 ^ ((3 * k + 7) / 4) := by
        rw [hdiv4, pow_add]; ring
      have hmul : ((3 * (k + 4) + 7) / 2) * 2 ^ ((3 * (k + 4) + 7) / 4) ≤
          16 * (((3 * k + 7) / 2) * 2 ^ ((3 * k + 7) / 4)) := by
        rw [hpow3]
        calc ((3 * (k + 4) + 7) / 2) * (8 * 2 ^ ((3 * k + 7) / 4))
            ≤ (2 * ((3 * k + 7) / 2)) * (8 * 2 ^ ((3 * k + 7) / 4)) :=
              Nat.mul_le_mul_right _ hdiv2
          _ = 16 * (((3 * k + 7) / 2) * 2 ^ ((3 * k + 7) / 4)) := by ring
      have hlin : (k + 4) + 2172 ≤ 16 * (k + 2172) := by omega
      rw [hpow4]
      calc 37 * ((k + 4) + 2172 +
            ((3 * (k + 4) + 7) / 2) * 2 ^ ((3 * (k + 4) + 7) / 4))
          ≤ 37 * (16 * (k + 2172) +
              16 * (((3 * k + 7) / 2) * 2 ^ ((3 * k + 7) / 4))) :=
            Nat.mul_le_mul_left 37 (Nat.add_le_add hlin hmul)
        _ = 16 * (37 * (k + 2172 +
              ((3 * k + 7) / 2) * 2 ^ ((3 * k + 7) / 4))) := by ring
        _ ≤ 16 * 2 ^ k := Nat.mul_le_mul_left 16 hih

private lemma c34_erdos699_large_ratio (n i j : ℕ)
    (h61 : 2 ^ 61 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hpow : j ^ 10 < n ^ 9) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno
  push Not at hno
  have hi : 1 ≤ i := by omega
  have hni : i ≤ n := by omega
  have hjn' : j ≤ n := by omega
  have hrough_dvd : c8_roughPart (n.choose i) i ∣ j.choose i :=
    c30_roughPart_dvd_choose n i j hi hij hjn hno
  have hCpos : 0 < j.choose i := Nat.choose_pos (le_of_lt hij)
  have hrough_le : c8_roughPart (n.choose i) i ≤ j.choose i :=
    Nat.le_of_dvd hCpos hrough_dvd
  have hsmooth_le : c6_smoothPart (n.choose i) i ≤ n ^ c6_primeCountLt i :=
    c10_smoothPart_le_pow_primeCount n i (by omega) hni
  have hchoose_le : n.choose i ≤ n ^ c6_primeCountLt i * j.choose i := by
    have heq := c33_eq_smooth_mul_rough (n.choose i) i (Nat.ne_of_gt (Nat.choose_pos hni))
    rw [heq]
    exact Nat.mul_le_mul hsmooth_le hrough_le
  have hpi : 10 * c6_primeCountLt i ≤ i := c33_ten_mul_primeCountLt_le i h61
  have hbd10 : (n.choose i) ^ 10 ≤ n ^ i * (j.choose i) ^ 10 := by
    calc
      (n.choose i) ^ 10
          ≤ (n ^ c6_primeCountLt i * j.choose i) ^ 10 := Nat.pow_le_pow_left hchoose_le 10
      _ = n ^ (10 * c6_primeCountLt i) * (j.choose i) ^ 10 := by
            rw [mul_pow, ← pow_mul, mul_comm (c6_primeCountLt i) 10]
      _ ≤ n ^ i * (j.choose i) ^ 10 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi)
  have hratio10 :
      (n ^ i * j.choose i) ^ 10 ≤ (j ^ i * n.choose i) ^ 10 :=
    Nat.pow_le_pow_left (c24_pow_mul_choose_le n j i hjn') 10
  have hcomb :
      n ^ (10 * i) * (j.choose i) ^ 10 ≤ (j ^ (10 * i) * n ^ i) * (j.choose i) ^ 10 := by
    calc
      n ^ (10 * i) * (j.choose i) ^ 10
          = (n ^ i * j.choose i) ^ 10 := by rw [mul_pow, ← pow_mul, mul_comm i 10]
      _ ≤ (j ^ i * n.choose i) ^ 10 := hratio10
      _ = j ^ (10 * i) * (n.choose i) ^ 10 := by rw [mul_pow, ← pow_mul, mul_comm i 10]
      _ ≤ j ^ (10 * i) * (n ^ i * (j.choose i) ^ 10) := Nat.mul_le_mul_left _ hbd10
      _ = (j ^ (10 * i) * n ^ i) * (j.choose i) ^ 10 := by ring
  have hstep1 : n ^ (10 * i) ≤ j ^ (10 * i) * n ^ i :=
    Nat.le_of_mul_le_mul_right hcomb (pow_pos hCpos 10)
  have hstep2 : n ^ (9 * i) ≤ j ^ (10 * i) := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < n) i)
    calc
      n ^ (9 * i) * n ^ i = n ^ (10 * i) := by rw [← pow_add]; congr 1; omega
      _ ≤ j ^ (10 * i) * n ^ i := hstep1
  have hlt : j ^ (10 * i) < n ^ (9 * i) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hpow (by omega)
  omega

private lemma c34_smoothPart_le_sqrt_pow_mul_primorial (n i k : ℕ) (hn : 0 < n) (hi : i ≤ n) :
    c6_smoothPart (n.choose i) (k + 1) ≤
      n ^ c6_primeCountLt (n.sqrt + 1) * c31_primorial k := by
  unfold c6_smoothPart c6_primeCountLt c31_primorial
  set S := (n.choose i).primeFactors.filter (· < k + 1)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ n.sqrt)]
  refine Nat.mul_le_mul ?_ ?_
  · calc
      ∏ p ∈ S.filter (fun p => p ≤ n.sqrt), p ^ ((n.choose i).factorization p)
          ≤ ∏ _p ∈ S.filter (fun p => p ≤ n.sqrt), n := by
            refine Finset.prod_le_prod fun p hp => ?_
            have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
            exact c33_pow_factorization_choose_le n i p hn hi
              (Nat.prime_of_mem_primeFactors hmem.1)
      _ = n ^ (S.filter (fun p => p ≤ n.sqrt)).card := by rw [Finset.prod_const]
      _ ≤ n ^ ((Finset.range (n.sqrt + 1)).filter Nat.Prime).card := by
            refine Nat.pow_le_pow_right hn ?_
            refine Finset.card_le_card fun p hp => ?_
            have hp1 := Finset.mem_filter.mp hp
            have hmem := Finset.mem_filter.mp hp1.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              Nat.prime_of_mem_primeFactors hmem.1⟩
  · calc
      ∏ p ∈ S.filter (fun p => ¬ p ≤ n.sqrt), p ^ ((n.choose i).factorization p)
          ≤ ∏ p ∈ S.filter (fun p => ¬ p ≤ n.sqrt), p := by
            refine Finset.prod_le_prod fun p hp => ?_
            have hp1 := Finset.mem_filter.mp hp
            have hmem := Finset.mem_filter.mp hp1.1
            have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem.1
            have hpow_le : p ^ ((n.choose i).factorization p) ≤ n :=
              c33_pow_factorization_choose_le n i p hn hi hp_prime
            have hv_le : (n.choose i).factorization p ≤ 1 := by
              by_contra hge
              have h2 : p ^ 2 ≤ n :=
                le_trans (Nat.pow_le_pow_right hp_prime.pos (by omega)) hpow_le
              have hsq : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
              have hle_p : n.sqrt + 1 ≤ p := by omega
              have hmul : (n.sqrt + 1) * (n.sqrt + 1) ≤ p ^ 2 := by
                rw [sq]
                exact Nat.mul_le_mul hle_p hle_p
              omega
            calc
              p ^ ((n.choose i).factorization p) ≤ p ^ 1 :=
                Nat.pow_le_pow_right hp_prime.pos hv_le
              _ = p := pow_one p
      _ ≤ ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p := by
            refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_
            · intro p hp
              have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.2,
                Nat.prime_of_mem_primeFactors hmem.1⟩
            · intro p hp _
              exact (Finset.mem_filter.mp hp).2.one_le

private lemma c34_erdos699_lt_two_mul (n i j : ℕ)
    (h61 : 2 ^ 61 ≤ i) (hij : i < j) (hj2 : j ≤ 2 * i) (hjn : j ≤ n / 2) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_cases hpow : j ^ 10 < n ^ 9
  · exact c34_erdos699_large_ratio n i j h61 hij hjn hpow
  · have hn9 : n ^ 9 ≤ j ^ 10 := by omega
    have hn2_le_j3 : n ^ 2 ≤ j ^ 3 := by
      by_contra hlt
      have h1 : j ^ 27 < n ^ 18 := by
        calc
          j ^ 27 = (j ^ 3) ^ 9 := by rw [← pow_mul]
          _ < (n ^ 2) ^ 9 := Nat.pow_lt_pow_left (by omega) (by omega)
          _ = n ^ 18 := by rw [← pow_mul]
      have h2 : n ^ 18 ≤ j ^ 20 := by
        calc
          n ^ 18 = (n ^ 9) ^ 2 := by rw [← pow_mul]
          _ ≤ (j ^ 10) ^ 2 := Nat.pow_le_pow_left hn9 2
          _ = j ^ 20 := by rw [← pow_mul]
      have h3 : j ^ 20 ≤ j ^ 27 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    by_contra hno
    have hno' : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j) :=
      fun p hp hip hd => hno ⟨p, hp, hip, hd⟩
    have hrough_dvd : c8_roughPart (n.choose i) i ∣ j.choose i :=
      c30_roughPart_dvd_choose n i j (by omega) hij hjn hno'
    have hrough_j1 : c8_roughPart (n.choose i) (j + 1) = 1 := by
      unfold c8_roughPart
      have hempty : (n.choose i).primeFactors.filter (j + 1 ≤ ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem.1
        have hdvd_i : p ∣ n.choose i := Nat.dvd_of_mem_primeFactors hmem.1
        have hv_pos : 1 ≤ (n.choose i).factorization p :=
          (hp_prime.dvd_iff_one_le_factorization
            (Nat.ne_of_gt (Nat.choose_pos (by omega)))).mp hdvd_i
        have hp_dvd_pow : p ∣ p ^ ((n.choose i).factorization p) :=
          dvd_trans (by simp) (Nat.pow_dvd_pow p hv_pos)
        have hmem_i : p ∈ (n.choose i).primeFactors.filter (i ≤ ·) :=
          Finset.mem_filter.mpr ⟨hmem.1, by omega⟩
        have hpow_dvd_rough :
            p ^ ((n.choose i).factorization p) ∣ c8_roughPart (n.choose i) i :=
          Finset.dvd_prod_of_mem (fun q => q ^ ((n.choose i).factorization q)) hmem_i
        have hp_dvd_choose : p ∣ j.choose i :=
          dvd_trans (dvd_trans hp_dvd_pow hpow_dvd_rough) hrough_dvd
        have hchoose_dvd_fact : j.choose i ∣ j.factorial := by
          refine ⟨i.factorial * (j - i).factorial, ?_⟩
          have h := Nat.choose_mul_factorial_mul_factorial (le_of_lt hij)
          linarith
        have hp_le_j : p ≤ j := hp_prime.dvd_factorial.mp (dvd_trans hp_dvd_choose hchoose_dvd_fact)
        omega
      rw [hempty, Finset.prod_empty]
    have hchoose_eq : n.choose i = c6_smoothPart (n.choose i) (j + 1) := by
      have heq := c33_eq_smooth_mul_rough (n.choose i) (j + 1)
        (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      rw [hrough_j1, mul_one] at heq
      exact heq
    have hchoose_le :
        (2 * j).choose i ≤ n ^ c6_primeCountLt (n.sqrt + 1) * c31_primorial j := by
      calc
        (2 * j).choose i ≤ n.choose i := Nat.choose_le_choose i (by omega)
        _ = c6_smoothPart (n.choose i) (j + 1) := hchoose_eq
        _ ≤ n ^ c6_primeCountLt (n.sqrt + 1) * c31_primorial j :=
            c34_smoothPart_le_sqrt_pow_mul_primorial n i j (by omega) (by omega)
    have h20j :
        20 ^ j * (2 * j).choose i ≤
          (2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1)) * 61 ^ j := by
      calc
        20 ^ j * (2 * j).choose i
            ≤ 20 ^ j * (n ^ c6_primeCountLt (n.sqrt + 1) * c31_primorial j) :=
              Nat.mul_le_mul_left _ hchoose_le
        _ = n ^ c6_primeCountLt (n.sqrt + 1) * (20 ^ j * c31_primorial j) := by ring
        _ ≤ n ^ c6_primeCountLt (n.sqrt + 1) * (2 ^ 2168 * 61 ^ j) :=
              Nat.mul_le_mul_left _ (c32_primorial_le_hanson j)
        _ = (2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1)) * 61 ^ j := by
              rw [← mul_assoc, mul_comm (n ^ c6_primeCountLt (n.sqrt + 1)) (2 ^ 2168)]
    set r := Nat.log 2 i
    have hr : 61 ≤ r := Nat.le_log_of_pow_le (by omega) h61
    have h2r : 2 ^ r ≤ i := Nat.pow_log_le_self 2 (by omega)
    have hi_lt : i < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) i
    set m := (3 * r + 7) / 2
    set q := (3 * r + 7) / 4
    have hj_lt : j < 2 ^ (r + 2) := by
      calc
        j ≤ 2 * i := hj2
        _ < 2 * 2 ^ (r + 1) := Nat.mul_lt_mul_of_pos_left hi_lt (by omega)
        _ = 2 ^ (r + 2) := by rw [← pow_succ']
    have hn_lt : n < 2 ^ m := by
      by_contra hge
      have h1 : (2 ^ m) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : j ^ 3 < (2 ^ (r + 2)) ^ 3 := Nat.pow_lt_pow_left hj_lt (by omega)
      have h3 : 2 ^ (3 * r + 6) ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [← pow_mul] at h1 h2
      have h3r : (r + 2) * 3 = 3 * r + 6 := by omega
      have h2m : m * 2 = 2 * m := by omega
      rw [h3r] at h2
      rw [h2m] at h1
      omega
    have hsqrt_le : n.sqrt + 1 ≤ 2 ^ (q + 1) := by
      have hm_le : m ≤ 2 * q + 1 := by omega
      have hn_lt_q : n < 2 ^ (2 * q + 1) :=
        lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by omega) hm_le)
      have hu2 : 2 ≤ 2 ^ q := by
        have hq1 : 1 ≤ q := by omega
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq1
      have hsq_ge : 2 ^ (2 * q + 1) ≤ (2 ^ (q + 1) - 1) ^ 2 := by
        set u := 2 ^ q
        have h2u : 2 ^ (q + 1) = 2 * u := by rw [pow_succ']
        have h2q1 : 2 ^ (2 * q + 1) = 2 * u ^ 2 := by
          rw [pow_succ', mul_comm 2 q, pow_mul]
        rw [h2u, h2q1]
        zify [show 1 ≤ 2 * u by omega]
        nlinarith
      have hnsq_lt : n.sqrt ^ 2 < (2 ^ (q + 1) - 1) ^ 2 :=
        lt_of_le_of_lt (Nat.sqrt_le' n) (lt_of_lt_of_le hn_lt_q hsq_ge)
      have hnsq : n.sqrt < 2 ^ (q + 1) - 1 := by
        by_contra hge
        have hle := Nat.pow_le_pow_left (by omega : 2 ^ (q + 1) - 1 ≤ n.sqrt) 2
        omega
      omega
    have hpi_le : c6_primeCountLt (n.sqrt + 1) ≤ 2 ^ q := by
      have h2 := c30_two_mul_primeCountLt_le (n.sqrt + 1)
      have h2q : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ']
      omega
    have hnpow : n ^ c6_primeCountLt (n.sqrt + 1) ≤ 2 ^ (m * 2 ^ q) := by
      calc
        n ^ c6_primeCountLt (n.sqrt + 1)
            ≤ (2 ^ m) ^ c6_primeCountLt (n.sqrt + 1) := Nat.pow_le_pow_left (le_of_lt hn_lt) _
        _ ≤ (2 ^ m) ^ (2 ^ q) := Nat.pow_le_pow_right (by omega) hpi_le
        _ = 2 ^ (m * 2 ^ q) := by rw [← pow_mul]
    set E := r + 2172 + m * 2 ^ q
    have hE_bound : 37 * E ≤ i := le_trans (c33_lt_two_mul_exp_bound r hr) h2r
    have h4i : 4 * i + 1 ≤ 2 ^ (r + 4) := by
      have h1 : 4 * i + 1 ≤ 4 * 2 ^ (r + 1) := by omega
      have h2 : 4 * 2 ^ (r + 1) = 2 ^ (r + 3) := by
        have : r + 3 = (r + 1) + 2 := by omega
        rw [this, pow_add]; ring
      have h3 : 2 ^ (r + 3) ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hfactor_le :
        (4 * i + 1) * (2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1)) ≤ 2 ^ E := by
      calc
        (4 * i + 1) * (2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1))
            ≤ 2 ^ (r + 4) * (2 ^ 2168 * 2 ^ (m * 2 ^ q)) :=
              Nat.mul_le_mul h4i (Nat.mul_le_mul_left _ hnpow)
        _ = 2 ^ E := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
    have h2E37 : (2 ^ E) ^ 37 ≤ 2 ^ i := by
      rw [← pow_mul, mul_comm E 37]
      exact Nat.pow_le_pow_right (by omega) hE_bound
    rcases c33_hanson_ratio_unimodal i j (by omega) (le_of_lt hij) hj2 with hcase1 | hcase2
    · have hmain1 : 80 ^ i * 61 ^ j ≤ (61 ^ i * 2 ^ E) * 61 ^ j := by
        calc
          80 ^ i * 61 ^ j = 4 ^ i * 20 ^ i * 61 ^ j := by rw [← mul_pow]; norm_num
          _ ≤ ((2 * i + 1) * (2 * i).choose i) * 20 ^ i * 61 ^ j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (c33_four_pow_le_choose_two_mul i))
          _ = (2 * i + 1) * (20 ^ i * (2 * i).choose i * 61 ^ j) := by ring
          _ ≤ (4 * i + 1) * (20 ^ j * (2 * j).choose i * 61 ^ i) :=
              Nat.mul_le_mul (by omega) hcase1
          _ = (4 * i + 1) * (20 ^ j * (2 * j).choose i) * 61 ^ i := by ring
          _ ≤ (4 * i + 1) * ((2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1)) * 61 ^ j) * 61 ^ i :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h20j)
          _ = 61 ^ i * ((4 * i + 1) * (2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1))) * 61 ^ j := by
              rw [← mul_assoc (4 * i + 1), mul_right_comm _ (61 ^ j) (61 ^ i), mul_comm _ (61 ^ i)]
          _ ≤ (61 ^ i * 2 ^ E) * 61 ^ j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfactor_le)
      have h80 : 80 ^ i ≤ 61 ^ i * 2 ^ E :=
        Nat.le_of_mul_le_mul_right hmain1 (pow_pos (by omega) j)
      have h37 : (80 ^ 37) ^ i ≤ (2 * 61 ^ 37) ^ i := by
        calc
          (80 ^ 37) ^ i = (80 ^ i) ^ 37 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (61 ^ i * 2 ^ E) ^ 37 := Nat.pow_le_pow_left h80 37
          _ = (61 ^ 37) ^ i * (2 ^ E) ^ 37 := by
              rw [mul_pow, ← pow_mul 61, mul_comm i 37, pow_mul 61]
          _ ≤ (61 ^ 37) ^ i * 2 ^ i := Nat.mul_le_mul_left _ h2E37
          _ = (2 * 61 ^ 37) ^ i := by rw [mul_pow, mul_comm (2 ^ i)]
      have hlt : (2 * 61 ^ 37) ^ i < (80 ^ 37) ^ i :=
        Nat.pow_lt_pow_left (by norm_num) (by omega)
      omega
    · have hmain2 : 102400 ^ i * 61 ^ j ≤ (100467 ^ i * 2 ^ E) * 61 ^ j := by
        have h102400 : (102400 : ℕ) ^ i = 256 ^ i * 20 ^ (2 * i) := by
          rw [pow_mul, ← mul_pow]
          norm_num
        have h100467 : (100467 : ℕ) ^ i = 27 ^ i * 61 ^ (2 * i) := by
          rw [pow_mul, ← mul_pow]
          norm_num
        calc
          102400 ^ i * 61 ^ j = 256 ^ i * 20 ^ (2 * i) * 61 ^ j := by rw [h102400]
          _ ≤ ((4 * i + 1) * 27 ^ i * (4 * i).choose i) * 20 ^ (2 * i) * 61 ^ j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (c33_four_pow_four_le i))
          _ = (4 * i + 1) * 27 ^ i * (20 ^ (2 * i) * (4 * i).choose i * 61 ^ j) := by ring
          _ ≤ (4 * i + 1) * 27 ^ i * (20 ^ j * (2 * j).choose i * 61 ^ (2 * i)) :=
              Nat.mul_le_mul_left _ hcase2
          _ = (4 * i + 1) * (20 ^ j * (2 * j).choose i) * (27 ^ i * 61 ^ (2 * i)) := by ring
          _ ≤ (4 * i + 1) * ((2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1)) * 61 ^ j) *
                (27 ^ i * 61 ^ (2 * i)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h20j)
          _ = 100467 ^ i * ((4 * i + 1) * (2 ^ 2168 * n ^ c6_primeCountLt (n.sqrt + 1))) *
                61 ^ j := by
              rw [← h100467, ← mul_assoc (4 * i + 1), mul_right_comm _ (61 ^ j) (100467 ^ i),
                mul_comm _ (100467 ^ i)]
          _ ≤ (100467 ^ i * 2 ^ E) * 61 ^ j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfactor_le)
      have h102 : 102400 ^ i ≤ 100467 ^ i * 2 ^ E :=
        Nat.le_of_mul_le_mul_right hmain2 (pow_pos (by omega) j)
      have h37 : (102400 ^ 37) ^ i ≤ (2 * 100467 ^ 37) ^ i := by
        calc
          (102400 ^ 37) ^ i = (102400 ^ i) ^ 37 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (100467 ^ i * 2 ^ E) ^ 37 := Nat.pow_le_pow_left h102 37
          _ = (100467 ^ 37) ^ i * (2 ^ E) ^ 37 := by
              rw [mul_pow, ← pow_mul 100467, mul_comm i 37, pow_mul 100467]
          _ ≤ (100467 ^ 37) ^ i * 2 ^ i := Nat.mul_le_mul_left _ h2E37
          _ = (2 * 100467 ^ 37) ^ i := by rw [mul_pow, mul_comm (2 ^ i)]
      have hlt : (2 * 100467 ^ 37) ^ i < (102400 ^ 37) ^ i :=
        Nat.pow_lt_pow_left (by norm_num) (by omega)
      omega

private lemma c40_factorial_mul_prod_Ioc (a b : ℕ) (hab : a ≤ b) :
    a.factorial * ∏ m ∈ Finset.Ioc a b, m = b.factorial := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Ioc a k := by simp
    rw [hIoc, Finset.prod_insert hnot, Nat.factorial_succ]
    calc
      a.factorial * ((k + 1) * ∏ m ∈ Finset.Ioc a k, m)
          = (k + 1) * (a.factorial * ∏ m ∈ Finset.Ioc a k, m) := by ring
      _ = (k + 1) * k.factorial := by rw [ih]

private lemma c40_prod_Ioc_eq_choose_mul_factorial (n i : ℕ) (hin : i ≤ n) :
    ∏ m ∈ Finset.Ioc (n - i) n, m = n.choose i * i.factorial := by
  have h1 := c40_factorial_mul_prod_Ioc (n - i) n (Nat.sub_le n i)
  have h2 := Nat.choose_mul_factorial_mul_factorial hin
  have hmul : (n - i).factorial * (∏ m ∈ Finset.Ioc (n - i) n, m) =
      (n - i).factorial * (n.choose i * i.factorial) := by
    rw [h1]
    calc
      n.factorial = n.choose i * i.factorial * (n - i).factorial := h2.symm
      _ = (n - i).factorial * (n.choose i * i.factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - i)) hmul

private lemma c40_prime_dvd_choose_of_dvd_mem_Ioc (n i m p : ℕ) (hin : i ≤ n)
    (hp : p.Prime) (hip : i < p) (hm : m ∈ Finset.Ioc (n - i) n) (hpm : p ∣ m) :
    p ∣ n.choose i := by
  have hprod : p ∣ ∏ x ∈ Finset.Ioc (n - i) n, x :=
    dvd_trans hpm (Finset.dvd_prod_of_mem _ hm)
  rw [c40_prod_Ioc_eq_choose_mul_factorial n i hin] at hprod
  rcases hp.dvd_mul.mp hprod with hch | hfac
  · exact hch
  · exfalso
    have hle := (hp.dvd_factorial).mp hfac
    omega

private def c43_M (m : ℕ) : ℕ := (6 * m).choose (3 * m) * (3 * m).choose m

private def c43_M1 (m : ℕ) : ℕ := (6 * m + 1).choose (3 * m) * (3 * m + 1).choose (m + 1)

private def c43_M5 (m : ℕ) : ℕ := (6 * m + 5).choose (3 * m + 2) * (3 * m + 3).choose (m + 1)

private lemma c43_M_mul_fact (m : ℕ) :
    c43_M m * ((3 * m).factorial * (2 * m).factorial * m.factorial) = (6 * m).factorial := by
  unfold c43_M
  have h1 : (3 * m).choose m * m.factorial * (2 * m).factorial = (3 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rwa [show 3 * m - m = 2 * m by omega] at h
  have h2 : (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial = (6 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    rwa [show 6 * m - 3 * m = 3 * m by omega] at h
  calc (6 * m).choose (3 * m) * (3 * m).choose m *
        ((3 * m).factorial * (2 * m).factorial * m.factorial)
      = (6 * m).choose (3 * m) * (3 * m).factorial *
        ((3 * m).choose m * m.factorial * (2 * m).factorial) := by ring
    _ = (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial := by rw [h1]
    _ = (6 * m).factorial := h2

private lemma c43_M1_mul_fact (m : ℕ) :
    c43_M1 m * ((3 * m).factorial * (2 * m).factorial * (m + 1).factorial) = (6 * m + 1).factorial := by
  unfold c43_M1
  have h1 : (3 * m + 1).choose (m + 1) * (m + 1).factorial * (2 * m).factorial = (3 * m + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * m + 1 by omega)
    rwa [show 3 * m + 1 - (m + 1) = 2 * m by omega] at h
  have h2 : (6 * m + 1).choose (3 * m) * (3 * m).factorial * (3 * m + 1).factorial = (6 * m + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m + 1 by omega)
    rwa [show 6 * m + 1 - 3 * m = 3 * m + 1 by omega] at h
  calc (6 * m + 1).choose (3 * m) * (3 * m + 1).choose (m + 1) *
        ((3 * m).factorial * (2 * m).factorial * (m + 1).factorial)
      = (6 * m + 1).choose (3 * m) * (3 * m).factorial *
        ((3 * m + 1).choose (m + 1) * (m + 1).factorial * (2 * m).factorial) := by ring
    _ = (6 * m + 1).choose (3 * m) * (3 * m).factorial * (3 * m + 1).factorial := by rw [h1]
    _ = (6 * m + 1).factorial := h2

private lemma c43_M5_mul_fact (m : ℕ) :
    c43_M5 m * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial) = (6 * m + 5).factorial := by
  unfold c43_M5
  have h1 : (3 * m + 3).choose (m + 1) * (m + 1).factorial * (2 * m + 2).factorial = (3 * m + 3).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * m + 3 by omega)
    rwa [show 3 * m + 3 - (m + 1) = 2 * m + 2 by omega] at h
  have h2 : (6 * m + 5).choose (3 * m + 2) * (3 * m + 2).factorial * (3 * m + 3).factorial = (6 * m + 5).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 * m + 2 ≤ 6 * m + 5 by omega)
    rwa [show 6 * m + 5 - (3 * m + 2) = 3 * m + 3 by omega] at h
  calc (6 * m + 5).choose (3 * m + 2) * (3 * m + 3).choose (m + 1) *
        ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial)
      = (6 * m + 5).choose (3 * m + 2) * (3 * m + 2).factorial *
        ((3 * m + 3).choose (m + 1) * (m + 1).factorial * (2 * m + 2).factorial) := by ring
    _ = (6 * m + 5).choose (3 * m + 2) * (3 * m + 2).factorial * (3 * m + 3).factorial := by rw [h1]
    _ = (6 * m + 5).factorial := h2

private lemma c43_M_succ_mul (m : ℕ) :
    c43_M (m + 1) * (m + 1) ^ 2 = c43_M m * (12 * (6 * m + 5) * (6 * m + 1)) := by
  have h1 := c43_M_mul_fact m
  have h2 := c43_M_mul_fact (m + 1)
  have hf6 : (6 * (m + 1)).factorial =
      (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) *
        (6 * m).factorial := by
    rw [show 6 * (m + 1) = (6 * m + 5) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 5 = (6 * m + 4) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 4 = (6 * m + 3) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 3 = (6 * m + 2) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 2 = (6 * m + 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.factorial_succ]; ring
  have hf3 : (3 * (m + 1)).factorial =
      (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
    rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Nat.factorial_succ]
    rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.factorial_succ]; ring
  have hf2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.factorial_succ]; ring
  have hf1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hpos : 0 < 2 * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + 1) *
      ((3 * m).factorial * (2 * m).factorial * m.factorial) := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc c43_M (m + 1) * (m + 1) ^ 2 *
        (2 * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + 1) *
          ((3 * m).factorial * (2 * m).factorial * m.factorial))
      = c43_M (m + 1) * ((3 * (m + 1)).factorial * (2 * (m + 1)).factorial * (m + 1).factorial) := by
          rw [hf3, hf2, hf1]; ring
    _ = (6 * (m + 1)).factorial := h2
    _ = (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) *
          (c43_M m * ((3 * m).factorial * (2 * m).factorial * m.factorial)) := by
          rw [hf6, h1]
    _ = c43_M m * (12 * (6 * m + 5) * (6 * m + 1)) *
        (2 * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + 1) *
          ((3 * m).factorial * (2 * m).factorial * m.factorial)) := by ring

private lemma c43_M_le (m : ℕ) : c43_M m ≤ 432 ^ m := by
  induction m with
  | zero => simp [c43_M]
  | succ m ih =>
    have hmul := c43_M_succ_mul m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc c43_M (m + 1) * (m + 1) ^ 2
        = c43_M m * (12 * (6 * m + 5) * (6 * m + 1)) := hmul
      _ ≤ 432 ^ m * (432 * (m + 1) ^ 2) := by
          apply Nat.mul_le_mul ih
          nlinarith
      _ = 432 ^ (m + 1) * (m + 1) ^ 2 := by ring

private lemma c43_M1_le (m : ℕ) : c43_M1 m ≤ 6 * 432 ^ m := by
  have h1 := c43_M_mul_fact m
  have h2 := c43_M1_mul_fact m
  have heq : c43_M1 m * (m + 1) = c43_M m * (6 * m + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (3 * m).factorial * (2 * m).factorial * m.factorial by positivity)
    calc c43_M1 m * (m + 1) * ((3 * m).factorial * (2 * m).factorial * m.factorial)
        = c43_M1 m * ((3 * m).factorial * (2 * m).factorial * (m + 1).factorial) := by
            rw [Nat.factorial_succ]; ring
      _ = (6 * m + 1).factorial := h2
      _ = (6 * m + 1) * (6 * m).factorial := Nat.factorial_succ (6 * m)
      _ = (6 * m + 1) * (c43_M m * ((3 * m).factorial * (2 * m).factorial * m.factorial)) := by rw [h1]
      _ = c43_M m * (6 * m + 1) * ((3 * m).factorial * (2 * m).factorial * m.factorial) := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m + 1 by omega)
  calc c43_M1 m * (m + 1) = c43_M m * (6 * m + 1) := heq
    _ ≤ 432 ^ m * (6 * (m + 1)) := Nat.mul_le_mul (c43_M_le m) (by omega)
    _ = 6 * 432 ^ m * (m + 1) := by ring

private lemma c43_M5_le (m : ℕ) : c43_M5 m ≤ 216 * 432 ^ m := by
  have h1 := c43_M5_mul_fact m
  have h2 := c43_M_mul_fact (m + 1)
  have hpos : 0 < (3 * m + 3) * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial) := by
    positivity
  have heq : 2 * c43_M5 m = c43_M (m + 1) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc 2 * c43_M5 m * ((3 * m + 3) * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial))
        = (6 * m + 6) * (c43_M5 m * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial)) := by ring
      _ = (6 * m + 5 + 1) * (6 * m + 5).factorial := by rw [h1]
      _ = (6 * m + 5 + 1).factorial := (Nat.factorial_succ (6 * m + 5)).symm
      _ = (6 * (m + 1)).factorial := by congr 1
      _ = c43_M (m + 1) * ((3 * (m + 1)).factorial * (2 * (m + 1)).factorial * (m + 1).factorial) := h2.symm
      _ = c43_M (m + 1) * ((3 * m + 3) * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial)) := by
          have hf3 : (3 * (m + 1)).factorial = (3 * m + 3) * (3 * m + 2).factorial := by
            rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Nat.factorial_succ]
          rw [hf3, show 2 * (m + 1) = 2 * m + 2 by omega]; ring
  have hM := c43_M_le (m + 1)
  rw [pow_succ'] at hM
  omega

private lemma c43_div_add_div_add_div_le (a b c d : ℕ) :
    a / d + b / d + c / d ≤ (a + b + c) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [Nat.le_div_iff_mul_le hdpos]
    have h1 := Nat.div_mul_le_self a d
    have h2 := Nat.div_mul_le_self b d
    have h3 := Nat.div_mul_le_self c d
    nlinarith

private lemma c43_div_le_of_lt_succ_mul (a p k : ℕ) (hp : 0 < p) (h : a < (k + 1) * p) : a / p ≤ k := by
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).2 h)

private lemma c43_prime_dvd_M1 (m p : ℕ) (hp : p.Prime) (hlo : m + 1 < p) (hhi : p ≤ 6 * m + 1) :
    p ∣ c43_M1 m := by
  have : Fact p.Prime := ⟨hp⟩
  have hM1_ne : c43_M1 m ≠ 0 := by
    have h := c43_M1_mul_fact m
    intro hz; rw [hz, zero_mul] at h
    exact (Nat.factorial_ne_zero _) h.symm
  have hval : padicValNat p (c43_M1 m) + padicValNat p (3 * m).factorial +
      padicValNat p (2 * m).factorial + padicValNat p (m + 1).factorial =
      padicValNat p (6 * m + 1).factorial := by
    have h := congrArg (padicValNat p) (c43_M1_mul_fact m)
    rw [padicValNat.mul hM1_ne (by positivity),
        padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
        padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
    omega
  set K := Nat.log p (6 * m + 1) + 1
  have hf6 := padicValNat_factorial (p := p) (n := 6 * m + 1) (b := K) (Nat.lt_succ_self _)
  have hf3 := padicValNat_factorial (p := p) (n := 3 * m) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf2 := padicValNat_factorial (p := p) (n := 2 * m) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf1 := padicValNat_factorial (p := p) (n := m + 1) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hK1 : 1 ∈ Finset.Ico 1 K := by
    simp only [Finset.mem_Ico, le_refl, true_and, K]
    have : 1 ≤ Nat.log p (6 * m + 1) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hhi)
    omega
  have hstrict : (3 * m) / p ^ 1 + (2 * m) / p ^ 1 + (m + 1) / p ^ 1 < (6 * m + 1) / p ^ 1 := by
    simp only [pow_one]
    have h0 : (m + 1) / p = 0 := Nat.div_eq_of_lt hlo
    rw [h0, add_zero]
    by_cases h3 : 3 * m < p
    · have ha : (3 * m) / p = 0 := Nat.div_eq_of_lt h3
      have hb : (2 * m) / p = 0 := Nat.div_eq_of_lt (by omega)
      have hc : 1 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
      omega
    · by_cases h2 : 2 * m < p
      · have ha : (3 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
        have hb : (2 * m) / p = 0 := Nat.div_eq_of_lt h2
        have hc : 2 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
        omega
      · by_cases h32 : 3 * m < 2 * p
        · have ha : (3 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hb : (2 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 3 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
        · have ha : (3 * m) / p ≤ 2 := c43_div_le_of_lt_succ_mul _ _ 2 hp.pos (by omega)
          have hb : (2 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 4 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
  have hsum : ∑ k ∈ Finset.Ico 1 K, ((3 * m) / p ^ k + (2 * m) / p ^ k + (m + 1) / p ^ k) <
      ∑ k ∈ Finset.Ico 1 K, (6 * m + 1) / p ^ k := by
    apply Finset.sum_lt_sum
    · intro k _
      have := c43_div_add_div_add_div_le (3 * m) (2 * m) (m + 1) (p ^ k)
      rwa [show 3 * m + 2 * m + (m + 1) = 6 * m + 1 by omega] at this
    · exact ⟨1, hK1, hstrict⟩
  simp only [Finset.sum_add_distrib] at hsum
  have hvpos : 1 ≤ padicValNat p (c43_M1 m) := by omega
  by_contra hnd
  have hz := padicValNat.eq_zero_of_not_dvd hnd
  omega

private lemma c43_prime_dvd_M5 (m p : ℕ) (hm : 1 ≤ m) (hp : p.Prime) (hlo : m + 1 < p)
    (hhi : p ≤ 6 * m + 5) : p ∣ c43_M5 m := by
  have : Fact p.Prime := ⟨hp⟩
  have hM5_ne : c43_M5 m ≠ 0 := by
    have h := c43_M5_mul_fact m
    intro hz; rw [hz, zero_mul] at h
    exact (Nat.factorial_ne_zero _) h.symm
  have hval : padicValNat p (c43_M5 m) + padicValNat p (3 * m + 2).factorial +
      padicValNat p (2 * m + 2).factorial + padicValNat p (m + 1).factorial =
      padicValNat p (6 * m + 5).factorial := by
    have h := congrArg (padicValNat p) (c43_M5_mul_fact m)
    rw [padicValNat.mul hM5_ne (by positivity),
        padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
        padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
    omega
  set K := Nat.log p (6 * m + 5) + 1
  have hf6 := padicValNat_factorial (p := p) (n := 6 * m + 5) (b := K) (Nat.lt_succ_self _)
  have hf3 := padicValNat_factorial (p := p) (n := 3 * m + 2) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf2 := padicValNat_factorial (p := p) (n := 2 * m + 2) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf1 := padicValNat_factorial (p := p) (n := m + 1) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hK1 : 1 ∈ Finset.Ico 1 K := by
    simp only [Finset.mem_Ico, le_refl, true_and, K]
    have : 1 ≤ Nat.log p (6 * m + 5) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hhi)
    omega
  have hp_ne : p ≠ 2 * m + 2 := by
    intro heq
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have hstrict : (3 * m + 2) / p ^ 1 + (2 * m + 2) / p ^ 1 + (m + 1) / p ^ 1 <
      (6 * m + 5) / p ^ 1 := by
    simp only [pow_one]
    have h0 : (m + 1) / p = 0 := Nat.div_eq_of_lt hlo
    rw [h0, add_zero]
    by_cases h3 : 3 * m + 2 < p
    · have ha : (3 * m + 2) / p = 0 := Nat.div_eq_of_lt h3
      have hb : (2 * m + 2) / p = 0 := Nat.div_eq_of_lt (by omega)
      have hc : 1 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
      omega
    · by_cases h2 : 2 * m + 2 < p
      · have ha : (3 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
        have hb : (2 * m + 2) / p = 0 := Nat.div_eq_of_lt h2
        have hc : 2 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
        omega
      · by_cases h32 : 3 * m + 2 < 2 * p
        · have ha : (3 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hb : (2 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 3 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
        · have ha : (3 * m + 2) / p ≤ 2 := c43_div_le_of_lt_succ_mul _ _ 2 hp.pos (by omega)
          have hb : (2 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 4 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
  have hsum : ∑ k ∈ Finset.Ico 1 K, ((3 * m + 2) / p ^ k + (2 * m + 2) / p ^ k + (m + 1) / p ^ k) <
      ∑ k ∈ Finset.Ico 1 K, (6 * m + 5) / p ^ k := by
    apply Finset.sum_lt_sum
    · intro k _
      have := c43_div_add_div_add_div_le (3 * m + 2) (2 * m + 2) (m + 1) (p ^ k)
      rwa [show 3 * m + 2 + (2 * m + 2) + (m + 1) = 6 * m + 5 by omega] at this
    · exact ⟨1, hK1, hstrict⟩
  simp only [Finset.sum_add_distrib] at hsum
  have hvpos : 1 ≤ padicValNat p (c43_M5 m) := by omega
  by_contra hnd
  have hz := padicValNat.eq_zero_of_not_dvd hnd
  omega

private lemma c43_prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (N : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (Finset.mem_insert_self a s)
    have ha_d : a ∣ N := hd a (Finset.mem_insert_self a s)
    have hs_d : (∏ p ∈ s, p) ∣ N := ih (fun p hp' => hp p (Finset.mem_insert_of_mem hp'))
      (fun p hp' => hd p (Finset.mem_insert_of_mem hp'))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hps
      have hp_p : p.Prime := hp p (Finset.mem_insert_of_mem hps)
      have hne : a ≠ p := fun h => ha (h ▸ hps)
      exact (ha_p.coprime_iff_not_dvd).2 (fun h => hne ((hp_p.eq_one_or_self_of_dvd a h).resolve_left ha_p.ne_one))
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

private lemma c43_primorial_split (a b : ℕ) (hab : a ≤ b) :
    ∏ p ∈ (Finset.Iic b).filter Nat.Prime, p =
      (∏ p ∈ (Finset.Iic a).filter Nat.Prime, p) *
      (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, p) := by
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpb, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨hpa, hp⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
    · rintro (⟨hpa, hp⟩ | ⟨⟨_, hpb⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hpb, hp⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc] at h1 h2
    omega

private lemma c43_primorial_step_not_prime (x : ℕ) (hx : 1 ≤ x) (hnp : ¬ x.Prime) :
    ∏ p ∈ (Finset.Iic x).filter Nat.Prime, p =
      ∏ p ∈ (Finset.Iic (x - 1)).filter Nat.Prime, p := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Iic]
  constructor
  · rintro ⟨hpx, hp⟩
    refine ⟨?_, hp⟩
    by_contra hlt
    have heq : p = x := by omega
    exact hnp (heq ▸ hp)
  · rintro ⟨hpx, hp⟩
    exact ⟨by omega, hp⟩

private lemma c43_primorial_step_prime (x : ℕ) (hx : x.Prime) :
    ∏ p ∈ (Finset.Iic x).filter Nat.Prime, p =
      (∏ p ∈ (Finset.Iic (x - 1)).filter Nat.Prime, p) * x := by
  have hmem : x ∉ (Finset.Iic (x - 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Iic, not_and]
    intro hle; have := hx.pos; omega
  have heq : (Finset.Iic x).filter Nat.Prime =
      insert x ((Finset.Iic (x - 1)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
    constructor
    · rintro ⟨hpx, hpp⟩
      by_cases h : p = x
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hpp⟩
    · rintro (rfl | ⟨hpx, hpp⟩)
      · exact ⟨le_rfl, hx⟩
      · exact ⟨by omega, hpp⟩
  rw [heq, Finset.prod_insert hmem, mul_comm]

private def c43_prim : ℕ → ℕ
  | 0 => 1
  | n + 1 => if (n + 1).Prime then c43_prim n * (n + 1) else c43_prim n

private lemma c43_primorial_eq_prim (x : ℕ) :
    ∏ p ∈ (Finset.Iic x).filter Nat.Prime, p = c43_prim x := by
  induction x with
  | zero => simp [c43_prim, Nat.not_prime_zero]
  | succ n ih =>
    by_cases hp : (n + 1).Prime
    · rw [c43_primorial_step_prime (n + 1) hp, Nat.add_sub_cancel, ih]
      simp [c43_prim, hp]
    · rw [c43_primorial_step_not_prime (n + 1) (by omega) hp, Nat.add_sub_cancel, ih]
      simp [c43_prim, hp]

private lemma c43_prim_le_step (a b : ℕ) (hab : a ≤ b)
    (hnp : ∀ k, a < k → k ≤ b → ¬ k.Prime) : c43_prim b = c43_prim a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hkn : ¬ (k + 1).Prime := hnp (k + 1) (by omega) le_rfl
    have hprev : c43_prim k = c43_prim a := ih (fun m h1 h2 => hnp m h1 (by omega))
    simp [c43_prim, hkn, hprev]

private lemma c43_pow3_pow4_36 (m : ℕ) (hm : 13 ≤ m) : 36 * 3 ^ m ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 36 * 3 ^ (k + 1) = 3 * (36 * 3 ^ k) := by ring
      _ ≤ 3 * 4 ^ k := Nat.mul_le_mul_left 3 ih
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 4 ^ (k + 1) := by ring

private lemma c43_pow3_pow4_9 (m : ℕ) (hm : 3 ≤ m) : 9 * 3 ^ m ≤ 4 * 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 9 * 3 ^ (k + 1) = 3 * (9 * 3 ^ k) := by ring
      _ ≤ 3 * (4 * 4 ^ k) := Nat.mul_le_mul_left 3 ih
      _ ≤ 4 * (4 * 4 ^ k) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * 4 ^ (k + 1) := by ring

private lemma c43_primorial_sq_le_twelve_pow_small (x : ℕ) (hx : x ≤ 73) :
    (∏ p ∈ (Finset.Iic x).filter Nat.Prime, p) ^ 2 ≤ 12 ^ x := by
  rw [c43_primorial_eq_prim]
  have hmono : ∀ a b, a ≤ b → c43_prim a ≤ c43_prim b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      change c43_prim a ≤ if (k + 1).Prime then c43_prim k * (k + 1) else c43_prim k
      split_ifs
      · exact le_trans ih (Nat.le_mul_of_pos_right _ (by omega))
      · exact ih
  have hp_eq : ∀ n, (n + 1).Prime → c43_prim (n + 1) = c43_prim n * (n + 1) := by
    intro n hn; simp [c43_prim, hn]
  have hnp_eq : ∀ n, ¬ (n + 1).Prime → c43_prim (n + 1) = c43_prim n := by
    intro n hn; simp [c43_prim, hn]
  have v0 : c43_prim 0 = 1 := rfl
  have v1 : c43_prim 1 = 1 := by rw [hnp_eq 0 (by norm_num), v0]
  have v2 : c43_prim 2 = 2 := by rw [hp_eq 1 (by norm_num), v1]
  have v3 : c43_prim 3 = 6 := by rw [hp_eq 2 (by norm_num), v2]
  have v4 : c43_prim 4 = 6 := by rw [hnp_eq 3 (by norm_num), v3]
  have v5 : c43_prim 5 = 30 := by rw [hp_eq 4 (by norm_num), v4]
  have v6 : c43_prim 6 = 30 := by rw [hnp_eq 5 (by norm_num), v5]
  have v7 : c43_prim 7 = 210 := by rw [hp_eq 6 (by norm_num), v6]
  have v10 : c43_prim 10 = 210 := by
    rw [c43_prim_le_step 7 10 (by omega), v7]
    intro k h1 h2; interval_cases k <;> norm_num
  have v11 : c43_prim 11 = 2310 := by rw [hp_eq 10 (by norm_num), v10]
  have v12 : c43_prim 12 = 2310 := by rw [hnp_eq 11 (by norm_num), v11]
  have v13 : c43_prim 13 = 30030 := by rw [hp_eq 12 (by norm_num), v12]
  have v16 : c43_prim 16 = 30030 := by
    rw [c43_prim_le_step 13 16 (by omega), v13]
    intro k h1 h2; interval_cases k <;> norm_num
  have v17 : c43_prim 17 = 510510 := by rw [hp_eq 16 (by norm_num), v16]
  have v18 : c43_prim 18 = 510510 := by rw [hnp_eq 17 (by norm_num), v17]
  have v19 : c43_prim 19 = 9699690 := by rw [hp_eq 18 (by norm_num), v18]
  have v22 : c43_prim 22 = 9699690 := by
    rw [c43_prim_le_step 19 22 (by omega), v19]
    intro k h1 h2; interval_cases k <;> norm_num
  have v23 : c43_prim 23 = 223092870 := by rw [hp_eq 22 (by norm_num), v22]
  have v28 : c43_prim 28 = 223092870 := by
    rw [c43_prim_le_step 23 28 (by omega), v23]
    intro k h1 h2; interval_cases k <;> norm_num
  have v29 : c43_prim 29 = 6469693230 := by rw [hp_eq 28 (by norm_num), v28]
  have v30 : c43_prim 30 = 6469693230 := by rw [hnp_eq 29 (by norm_num), v29]
  have v31 : c43_prim 31 = 200560490130 := by rw [hp_eq 30 (by norm_num), v30]
  have v36 : c43_prim 36 = 200560490130 := by
    rw [c43_prim_le_step 31 36 (by omega), v31]
    intro k h1 h2; interval_cases k <;> norm_num
  have v37 : c43_prim 37 = 7420738134810 := by rw [hp_eq 36 (by norm_num), v36]
  have v40 : c43_prim 40 = 7420738134810 := by
    rw [c43_prim_le_step 37 40 (by omega), v37]
    intro k h1 h2; interval_cases k <;> norm_num
  have v41 : c43_prim 41 = 304250263527210 := by rw [hp_eq 40 (by norm_num), v40]
  have v42 : c43_prim 42 = 304250263527210 := by rw [hnp_eq 41 (by norm_num), v41]
  have v43 : c43_prim 43 = 13082761331670030 := by rw [hp_eq 42 (by norm_num), v42]
  have v46 : c43_prim 46 = 13082761331670030 := by
    rw [c43_prim_le_step 43 46 (by omega), v43]
    intro k h1 h2; interval_cases k <;> norm_num
  have v47 : c43_prim 47 = 614889782588491410 := by rw [hp_eq 46 (by norm_num), v46]
  have v52 : c43_prim 52 = 614889782588491410 := by
    rw [c43_prim_le_step 47 52 (by omega), v47]
    intro k h1 h2; interval_cases k <;> norm_num
  have v53 : c43_prim 53 = 32589158477190044730 := by rw [hp_eq 52 (by norm_num), v52]
  have v58 : c43_prim 58 = 32589158477190044730 := by
    rw [c43_prim_le_step 53 58 (by omega), v53]
    intro k h1 h2; interval_cases k <;> norm_num
  have v59 : c43_prim 59 = 1922760350154212639070 := by rw [hp_eq 58 (by norm_num), v58]
  have v60 : c43_prim 60 = 1922760350154212639070 := by rw [hnp_eq 59 (by norm_num), v59]
  have v61 : c43_prim 61 = 117288381359406970983270 := by rw [hp_eq 60 (by norm_num), v60]
  have v66 : c43_prim 66 = 117288381359406970983270 := by
    rw [c43_prim_le_step 61 66 (by omega), v61]
    intro k h1 h2; interval_cases k <;> norm_num
  have v67 : c43_prim 67 = 7858321551080267055879090 := by rw [hp_eq 66 (by norm_num), v66]
  have v70 : c43_prim 70 = 7858321551080267055879090 := by
    rw [c43_prim_le_step 67 70 (by omega), v67]
    intro k h1 h2; interval_cases k <;> norm_num
  have v71 : c43_prim 71 = 557940830126698960967415390 := by rw [hp_eq 70 (by norm_num), v70]
  have v72 : c43_prim 72 = 557940830126698960967415390 := by rw [hnp_eq 71 (by norm_num), v71]
  have v73 : c43_prim 73 = 40729680599249024150621323470 := by rw [hp_eq 72 (by norm_num), v72]
  have check : ∀ a b, a ≤ x → x ≤ b → c43_prim b ^ 2 ≤ 12 ^ a → c43_prim x ^ 2 ≤ 12 ^ x := by
    intro a b hax hxb hba
    calc c43_prim x ^ 2 ≤ c43_prim b ^ 2 := Nat.pow_le_pow_left (hmono x b hxb) 2
      _ ≤ 12 ^ a := hba
      _ ≤ 12 ^ x := Nat.pow_le_pow_right (by omega) hax
  by_cases h1 : x ≤ 1
  · exact check 0 1 (by omega) h1 (by rw [v1]; norm_num)
  · by_cases h2 : x ≤ 2
    · exact check 2 2 (by omega) h2 (by rw [v2]; norm_num)
    · by_cases h3 : x ≤ 4
      · exact check 3 4 (by omega) h3 (by rw [v4]; norm_num)
      · by_cases h5 : x ≤ 6
        · exact check 5 6 (by omega) h5 (by rw [v6]; norm_num)
        · by_cases h7 : x ≤ 10
          · exact check 7 10 (by omega) h7 (by rw [v10]; norm_num)
          · by_cases h11 : x ≤ 12
            · exact check 11 12 (by omega) h11 (by rw [v12]; norm_num)
            · by_cases h13 : x ≤ 16
              · exact check 13 16 (by omega) h13 (by rw [v16]; norm_num)
              · by_cases h17 : x ≤ 18
                · exact check 17 18 (by omega) h17 (by rw [v18]; norm_num)
                · by_cases h19 : x ≤ 22
                  · exact check 19 22 (by omega) h19 (by rw [v22]; norm_num)
                  · by_cases h23 : x ≤ 28
                    · exact check 23 28 (by omega) h23 (by rw [v28]; norm_num)
                    · by_cases h29 : x ≤ 30
                      · exact check 29 30 (by omega) h29 (by rw [v30]; norm_num)
                      · by_cases h31 : x ≤ 36
                        · exact check 31 36 (by omega) h31 (by rw [v36]; norm_num)
                        · by_cases h37 : x ≤ 40
                          · exact check 37 40 (by omega) h37 (by rw [v40]; norm_num)
                          · by_cases h41 : x ≤ 42
                            · exact check 41 42 (by omega) h41 (by rw [v42]; norm_num)
                            · by_cases h43 : x ≤ 46
                              · exact check 43 46 (by omega) h43 (by rw [v46]; norm_num)
                              · by_cases h47 : x ≤ 52
                                · exact check 47 52 (by omega) h47 (by rw [v52]; norm_num)
                                · by_cases h53 : x ≤ 58
                                  · exact check 53 58 (by omega) h53 (by rw [v58]; norm_num)
                                  · by_cases h59 : x ≤ 60
                                    · exact check 59 60 (by omega) h59 (by rw [v60]; norm_num)
                                    · by_cases h61 : x ≤ 66
                                      · exact check 61 66 (by omega) h61 (by rw [v66]; norm_num)
                                      · by_cases h67 : x ≤ 70
                                        · exact check 67 70 (by omega) h67 (by rw [v70]; norm_num)
                                        · by_cases h71 : x ≤ 72
                                          · exact check 71 72 (by omega) h71 (by rw [v72]; norm_num)
                                          · exact check 73 73 (by omega) hx (by rw [v73]; norm_num)

private lemma c43_primorial_sq_le_twelve_pow (x : ℕ) :
    (∏ p ∈ (Finset.Iic x).filter Nat.Prime, p) ^ 2 ≤ 12 ^ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x ≤ 73
    · exact c43_primorial_sq_le_twelve_pow_small x hsmall
    · by_cases hxp : x.Prime
      · have hmod : x % 6 = 1 ∨ x % 6 = 5 := by
          have h2 : ¬ 2 ∣ x := fun h => by
            rcases hxp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
          have h3 : ¬ 3 ∣ x := fun h => by
            rcases hxp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
          omega
        set m := x / 6
        rcases hmod with hm1 | hm5
        · have hx_eq : x = 6 * m + 1 := by omega
          have hm13 : 13 ≤ m := by omega
          have hsplit := c43_primorial_split (m + 1) x (by omega)
          have hM1_pos : 0 < c43_M1 m := by
            have h := c43_M1_mul_fact m
            by_contra hz
            have : c43_M1 m = 0 := by omega
            rw [this, zero_mul] at h
            exact (Nat.factorial_ne_zero _) h.symm
          have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p) ∣ c43_M1 m := by
            apply c43_prod_primes_dvd_of_forall_dvd
            · intro p hp; exact (Finset.mem_filter.1 hp).2
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨hIoc, hpp⟩
              rcases Finset.mem_Ioc.1 hIoc with ⟨hlo, hhi⟩
              exact c43_prime_dvd_M1 m p hpp hlo (by omega)
          have hprod_le : ∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p ≤ 6 * 432 ^ m :=
            le_trans (Nat.le_of_dvd hM1_pos hdvd) (c43_M1_le m)
          have hih : (∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 ≤ 12 ^ (m + 1) :=
            ih (m + 1) (by omega)
          have h36 : 36 * 3 ^ m ≤ 4 ^ m := c43_pow3_pow4_36 m hm13
          have hpow_eq : (6 * 432 ^ m) ^ 2 = 36 * 9 ^ m * 12 ^ (4 * m) := by
            calc (6 * 432 ^ m) ^ 2 = 36 * (432 ^ 2) ^ m := by
                  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
              _ = 36 * (9 * 12 ^ 4) ^ m := by norm_num
              _ = 36 * 9 ^ m * 12 ^ (4 * m) := by rw [mul_pow, ← pow_mul]; ring
          have h9_12 : 36 * 9 ^ m ≤ 12 ^ m := by
            calc 36 * 9 ^ m = 36 * 3 ^ m * 3 ^ m := by
                  rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]; ring
              _ ≤ 4 ^ m * 3 ^ m := Nat.mul_le_mul_right _ h36
              _ = 12 ^ m := by rw [← mul_pow]; norm_num
          rw [hsplit, mul_pow, hx_eq]
          calc (∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 *
                (∏ p ∈ (Finset.Ioc (m + 1) (6 * m + 1)).filter Nat.Prime, p) ^ 2
              ≤ 12 ^ (m + 1) * (6 * 432 ^ m) ^ 2 :=
                Nat.mul_le_mul hih (Nat.pow_le_pow_left (by rwa [← hx_eq]) 2)
            _ = (36 * 9 ^ m) * 12 ^ (5 * m + 1) := by
                rw [hpow_eq]; ring_nf
            _ ≤ 12 ^ m * 12 ^ (5 * m + 1) := Nat.mul_le_mul_right _ h9_12
            _ = 12 ^ (6 * m + 1) := by rw [← pow_add]; congr 1; omega
        · have hx_eq : x = 6 * m + 5 := by omega
          have hm3 : 3 ≤ m := by omega
          have hsplit := c43_primorial_split (m + 1) x (by omega)
          have hM5_pos : 0 < c43_M5 m := by
            have h := c43_M5_mul_fact m
            by_contra hz
            have : c43_M5 m = 0 := by omega
            rw [this, zero_mul] at h
            exact (Nat.factorial_ne_zero _) h.symm
          have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p) ∣ c43_M5 m := by
            apply c43_prod_primes_dvd_of_forall_dvd
            · intro p hp; exact (Finset.mem_filter.1 hp).2
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨hIoc, hpp⟩
              rcases Finset.mem_Ioc.1 hIoc with ⟨hlo, hhi⟩
              exact c43_prime_dvd_M5 m p (by omega) hpp hlo (by omega)
          have hprod_le : ∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p ≤ 216 * 432 ^ m :=
            le_trans (Nat.le_of_dvd hM5_pos hdvd) (c43_M5_le m)
          have hih : (∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 ≤ 12 ^ (m + 1) :=
            ih (m + 1) (by omega)
          have h9 : 9 * 3 ^ m ≤ 4 * 4 ^ m := c43_pow3_pow4_9 m hm3
          have h4mul : 4 * (216 * 432 ^ m) ^ 2 = 9 * 9 ^ m * 12 ^ (4 * m + 4) := by
            calc 4 * (216 * 432 ^ m) ^ 2 = (4 * 216 ^ 2) * (432 ^ 2) ^ m := by
                  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; ring
              _ = (9 * 12 ^ 4) * (9 * 12 ^ 4) ^ m := by norm_num
              _ = 9 * 9 ^ m * 12 ^ (4 * m + 4) := by
                  rw [mul_pow, ← pow_mul, pow_add]; ring
          have h9_12 : 9 * 9 ^ m ≤ 4 * 12 ^ m := by
            calc 9 * 9 ^ m = 9 * 3 ^ m * 3 ^ m := by
                  rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]; ring
              _ ≤ (4 * 4 ^ m) * 3 ^ m := Nat.mul_le_mul_right _ h9
              _ = 4 * 12 ^ m := by rw [mul_assoc, ← mul_pow]; norm_num
          apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by omega)
          rw [hsplit, mul_pow, hx_eq]
          calc 4 * ((∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 *
                (∏ p ∈ (Finset.Ioc (m + 1) (6 * m + 5)).filter Nat.Prime, p) ^ 2)
              ≤ 4 * (12 ^ (m + 1) * (216 * 432 ^ m) ^ 2) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul hih (Nat.pow_le_pow_left (by rwa [← hx_eq]) 2))
            _ = 12 ^ (m + 1) * (4 * (216 * 432 ^ m) ^ 2) := by ring
            _ = (9 * 9 ^ m) * 12 ^ (5 * m + 5) := by
                rw [h4mul]; ring_nf
            _ ≤ (4 * 12 ^ m) * 12 ^ (5 * m + 5) := Nat.mul_le_mul_right _ h9_12
            _ = 4 * 12 ^ (6 * m + 5) := by rw [mul_assoc, ← pow_add]; congr 2; omega
      · rw [c43_primorial_step_not_prime x (by omega) hxp]
        calc (∏ p ∈ (Finset.Iic (x - 1)).filter Nat.Prime, p) ^ 2
            ≤ 12 ^ (x - 1) := ih (x - 1) (by omega)
          _ ≤ 12 ^ x := Nat.pow_le_pow_right (by omega) (by omega)

private lemma c46_rough_val_le (n i j p : ℕ) (hij : i ≤ j) (hjn : j ≤ n) (hp : p.Prime)
    (hndvd : ¬ p ∣ (n.choose i).gcd (n.choose j)) :
    padicValNat p (n.choose i) ≤ padicValNat p (j.choose i) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpi : p ∣ n.choose i
  · have hpj : ¬ p ∣ n.choose j := fun h => hndvd (Nat.dvd_gcd hpi h)
    have hvj : padicValNat p (n.choose j) = 0 := padicValNat.eq_zero_of_not_dvd hpj
    have hmul : n.choose j * j.choose i = n.choose i * (n - i).choose (j - i) :=
      Nat.choose_mul hij
    have h1 : n.choose j ≠ 0 := (Nat.choose_pos hjn).ne'
    have h2 : j.choose i ≠ 0 := (Nat.choose_pos hij).ne'
    have h3 : n.choose i ≠ 0 := (Nat.choose_pos (le_trans hij hjn)).ne'
    have h4 : (n - i).choose (j - i) ≠ 0 := (Nat.choose_pos (Nat.sub_le_sub_right hjn i)).ne'
    have hv : padicValNat p (n.choose j) + padicValNat p (j.choose i) =
        padicValNat p (n.choose i) + padicValNat p ((n - i).choose (j - i)) := by
      rw [← padicValNat.mul h1 h2, ← padicValNat.mul h3 h4, hmul]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hpi]
    exact Nat.zero_le _

private lemma c46_prod_Ioc_eq_factorial_mul_choose (n i : ℕ) (hin : i ≤ n) :
    ∏ m ∈ Finset.Ioc (n - i) n, m = i.factorial * n.choose i := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction i with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have hset : Finset.Ioc (n - (k + 1)) n = insert (n - k) (Finset.Ioc (n - k) n) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : n - k ∉ Finset.Ioc (n - k) n := by
      simp only [Finset.mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true]
    rw [hset, Finset.prod_insert hnotmem, ih hkn, Nat.descFactorial_succ]

private lemma c48_prime_dvd_choose_of_div_add_lt (n j p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r)
    (hjn : j ≤ n) (hlt : j / p ^ r + (n - j) / p ^ r < n / p ^ r) : p ∣ n.choose j := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt_val : padicValNat p j.factorial + padicValNat p (n - j).factorial <
      padicValNat p n.factorial := by
    set b := max (Nat.log p n + 1) (r + 1)
    have hbn : Nat.log p n < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hbj : Nat.log p j < b := lt_of_le_of_lt (Nat.log_mono_right hjn) hbn
    have hbnj : Nat.log p (n - j) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le n j)) hbn
    rw [padicValNat_factorial hbj, padicValNat_factorial hbnj, padicValNat_factorial hbn,
      ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro k _
      have hdpos : 0 < p ^ k := pow_pos hp.pos k
      rw [Nat.le_div_iff_mul_le hdpos, Nat.add_mul]
      have h1 := Nat.div_mul_le_self j (p ^ k)
      have h2 := Nat.div_mul_le_self (n - j) (p ^ k)
      omega
    · exact ⟨r, Finset.mem_Ico.mpr ⟨hr, lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_right _ _)⟩, hlt⟩
  have hch_pos : 0 < n.choose j := Nat.choose_pos hjn
  have heq := Nat.choose_mul_factorial_mul_factorial hjn
  have hv_eq : padicValNat p (n.choose j) + padicValNat p j.factorial +
      padicValNat p (n - j).factorial = padicValNat p n.factorial := by
    have h1 : padicValNat p (n.choose j * j.factorial * (n - j).factorial) =
        padicValNat p (n.choose j * j.factorial) + padicValNat p (n - j).factorial :=
      padicValNat.mul (Nat.mul_ne_zero (Nat.ne_of_gt hch_pos) (Nat.factorial_ne_zero j))
        (Nat.factorial_ne_zero (n - j))
    have h2 : padicValNat p (n.choose j * j.factorial) =
        padicValNat p (n.choose j) + padicValNat p j.factorial :=
      padicValNat.mul (Nat.ne_of_gt hch_pos) (Nat.factorial_ne_zero j)
    rw [← heq, h1, h2]
  have hv_pos : 1 ≤ padicValNat p (n.choose j) := by omega
  have hdvd1 : p ^ 1 ∣ n.choose j :=
    (padicValNat_dvd_iff_le (Nat.ne_of_gt hch_pos)).mpr hv_pos
  simpa using hdvd1

private lemma c48_odd_sub_prime_pow_dvd_central (n j t p r : ℕ) (hn : n = 2 * j ∨ n = 2 * j + 1)
    (hp : p.Prime) (hr : 1 ≤ r) (ht : t + 1 < p ^ r) (htn : t ≤ n) (hodd : Odd (n - t))
    (hdvd : p ^ r ∣ n - t) : p ∣ n.choose j := by
  rcases hdvd with ⟨k, hk⟩
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk_o
    · rcases hodd with ⟨u, hu⟩
      have hev : n - t = 2 * (p ^ r * m) := by rw [hk, hm]; ring
      omega
    · exact hk_o
  rcases hk_odd with ⟨q, hq⟩
  set d := p ^ r with hd_def
  have hd_ge2 : 2 ≤ d := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hnt : n = 2 * (q * d) + d + t := by
    have h1 : n - t = 2 * (q * d) + d := by rw [hk, hq]; ring
    omega
  have hn_div : n / d = 2 * q + 1 := by
    have h1 : n = t + d * (2 * q + 1) := by
      calc n = 2 * (q * d) + d + t := hnt
        _ = t + d * (2 * q + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hj_div : j / d = q := by
    have hlo : q * d ≤ j := by rcases hn with rfl | rfl <;> omega
    have hhi : j < d * (q + 1) := by
      have h1 : j < q * d + d := by rcases hn with rfl | rfl <;> omega
      calc j < q * d + d := h1
        _ = d * (q + 1) := by ring
    have h1 : q ≤ j / d := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
    have h2 : j / d < q + 1 := Nat.div_lt_of_lt_mul hhi
    omega
  have hnj_div : (n - j) / d = q := by
    have hlo : q * d ≤ n - j := by rcases hn with rfl | rfl <;> omega
    have hhi : n - j < d * (q + 1) := by
      have h1 : n - j < q * d + d := by rcases hn with rfl | rfl <;> omega
      calc n - j < q * d + d := h1
        _ = d * (q + 1) := by ring
    have h1 : q ≤ (n - j) / d := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
    have h2 : (n - j) / d < q + 1 := Nat.div_lt_of_lt_mul hhi
    omega
  have hjn : j ≤ n := by rcases hn with rfl | rfl <;> omega
  have hlt_d : j / d + (n - j) / d < n / d := by omega
  rw [hd_def] at hlt_d
  exact c48_prime_dvd_choose_of_div_add_lt n j p r hp hr hjn hlt_d

private lemma c48_odd_sub_prime_dvd_central (n i j t p : ℕ) (_hi : 3 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1) (ht : t < i) (hodd : Odd (n - t))
    (hp : p.Prime) (hpi : i < p) (hdvd : p ∣ n - t) : p ∣ n.choose j := by
  have htn : t ≤ n := by rcases hn with rfl | rfl <;> omega
  exact c48_odd_sub_prime_pow_dvd_central n j t p 1 hn hp (by norm_num)
    (by simp; omega) htn hodd (by simpa using hdvd)

private lemma c48_odd_sub_prime_sq_dvd_central (n i j t : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1) (ht : t < i) (hodd : Odd (n - t))
    (hpi : i.Prime) (hdvd : i ^ 2 ∣ n - t) : i ∣ n.choose j := by
  have htn : t ≤ n := by rcases hn with rfl | rfl <;> omega
  have ht2 : t + 1 < i ^ 2 := by nlinarith
  exact c48_odd_sub_prime_pow_dvd_central n j t i 2 hn hpi (by norm_num) ht2 htn hodd hdvd

private lemma c48_odd_Ioc_not_dvd_gt (n i j m p : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1)
    (hno : ∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j))
    (hm : m ∈ Finset.Ioc (n - i) n) (hodd : Odd m) (hp : p.Prime) (hpi : i < p) :
    ¬ p ∣ m := by
  intro hdvd
  have hin : i ≤ n := by rcases hn with rfl | rfl <;> omega
  have hm_lo : n - i < m := (Finset.mem_Ioc.mp hm).1
  have hm_hi : m ≤ n := (Finset.mem_Ioc.mp hm).2
  set t := n - m
  have hnt : n - t = m := by omega
  have ht : t < i := by omega
  have hdvd_j : p ∣ n.choose j :=
    c48_odd_sub_prime_dvd_central n i j t p hi hij hn ht (hnt ▸ hodd) hp hpi (hnt ▸ hdvd)
  have hdvd_prod : m ∣ ∏ x ∈ Finset.Ioc (n - i) n, x := Finset.dvd_prod_of_mem _ hm
  have hprod_eq : ∏ x ∈ Finset.Ioc (n - i) n, x = i.factorial * n.choose i :=
    c46_prod_Ioc_eq_factorial_mul_choose n i hin
  have hdvd_fac_ch : p ∣ i.factorial * n.choose i :=
    dvd_trans hdvd (hprod_eq ▸ hdvd_prod)
  have hnot_fac : ¬ p ∣ i.factorial := by
    rw [hp.dvd_factorial]
    omega
  have hdvd_i : p ∣ n.choose i :=
    (hp.dvd_mul.mp hdvd_fac_ch).resolve_left hnot_fac
  exact hno p hp (le_of_lt hpi) (Nat.dvd_gcd hdvd_i hdvd_j)

private lemma c48_odd_Ioc_not_sq_dvd_self (n i j m : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1)
    (hno : ∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j))
    (hm : m ∈ Finset.Ioc (n - i) n) (hodd : Odd m) (hpi : i.Prime) :
    ¬ i ^ 2 ∣ m := by
  intro hdvd
  have hin : i ≤ n := by rcases hn with rfl | rfl <;> omega
  have hm_lo : n - i < m := (Finset.mem_Ioc.mp hm).1
  have hm_hi : m ≤ n := (Finset.mem_Ioc.mp hm).2
  set t := n - m
  have hnt : n - t = m := by omega
  have ht : t < i := by omega
  have hdvd_j : i ∣ n.choose j :=
    c48_odd_sub_prime_sq_dvd_central n i j t hi hij hn ht (hnt ▸ hodd) hpi (hnt ▸ hdvd)
  have hdvd_prod : m ∣ ∏ x ∈ Finset.Ioc (n - i) n, x := Finset.dvd_prod_of_mem _ hm
  have hprod_eq : ∏ x ∈ Finset.Ioc (n - i) n, x = i.factorial * n.choose i :=
    c46_prod_Ioc_eq_factorial_mul_choose n i hin
  have hdvd_fac_ch : i ^ 2 ∣ i.factorial * n.choose i :=
    dvd_trans hdvd (hprod_eq ▸ hdvd_prod)
  have hfac_eq : i.factorial = i * (i - 1).factorial := by
    cases i with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have hdvd_mul : i ∣ (i - 1).factorial * n.choose i := by
    rw [hfac_eq, sq, mul_assoc] at hdvd_fac_ch
    exact (mul_dvd_mul_iff_left hpi.ne_zero).mp hdvd_fac_ch
  have hnot_fac : ¬ i ∣ (i - 1).factorial := by
    rw [hpi.dvd_factorial]
    omega
  have hdvd_i : i ∣ n.choose i :=
    (hpi.dvd_mul.mp hdvd_mul).resolve_left hnot_fac
  exact hno i hpi le_rfl (Nat.dvd_gcd hdvd_i hdvd_j)

private lemma c48_padicValNat_finset_prod (p : ℕ) (hp : p.Prime) (S : Finset ℕ)
    (hpos : ∀ x ∈ S, x ≠ 0) :
    padicValNat p (∏ x ∈ S, x) = ∑ x ∈ S, padicValNat p x := by
  have : Fact p.Prime := ⟨hp⟩
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha0 : a ≠ 0 := hpos a (Finset.mem_cons_self a s)
    have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx => hpos x (Finset.mem_cons_of_mem hx)
    have hprod0 : ∏ x ∈ s, x ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_cons, Finset.sum_cons, padicValNat.mul ha0 hprod0, ih hs0]

private lemma c49_two_pow_mul_fac_dvd_two_mul_fac (k : ℕ) :
    2 ^ k * k.factorial ∣ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : 2 ^ (n + 1) * (n + 1).factorial = (2 * n + 2) * (2 ^ n * n.factorial) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have h2 : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h1, h2]
    exact mul_dvd_mul_left (2 * n + 2) (dvd_mul_of_dvd_right ih _)

private lemma c49_two_pow_le_two_mul_padicValNat_fac (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m ≤ 2 * m * 2 ^ padicValNat 2 m.factorial := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    have hk1 : 1 ≤ m / 2 := by omega
    have hklt : m / 2 < m := by omega
    have hih := ih (m / 2) hklt hk1
    have hdvd : 2 ^ (m / 2) * (m / 2).factorial ∣ m.factorial :=
      dvd_trans (c49_two_pow_mul_fac_dvd_two_mul_fac (m / 2))
        (Nat.factorial_dvd_factorial (by omega))
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact Nat.factorial_ne_zero m hq
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : m / 2 + padicValNat 2 (m / 2).factorial ≤ padicValNat 2 m.factorial := by
      rw [hq, padicValNat.mul (mul_ne_zero (by positivity) (Nat.factorial_ne_zero _)) hq0,
          padicValNat.mul (by positivity) (Nat.factorial_ne_zero _), padicValNat.prime_pow]
      omega
    have hrem : m ≤ m / 2 + m / 2 + 1 := by omega
    calc 2 ^ m ≤ 2 ^ (m / 2 + m / 2 + 1) := Nat.pow_le_pow_right (by norm_num) hrem
      _ = 2 * 2 ^ (m / 2) * 2 ^ (m / 2) := by rw [pow_succ, pow_add]; ring
      _ ≤ 2 * 2 ^ (m / 2) * (2 * (m / 2) * 2 ^ padicValNat 2 (m / 2).factorial) :=
          Nat.mul_le_mul_left _ hih
      _ = 4 * (m / 2) * 2 ^ (m / 2 + padicValNat 2 (m / 2).factorial) := by
          rw [pow_add]; ring
      _ ≤ 2 * m * 2 ^ padicValNat 2 m.factorial :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hval)

private lemma c49_prod_Icc_eq_factorial (k : ℕ) : ∏ x ∈ Finset.Icc 1 k, x = k.factorial := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma c50_double_fac_eq_choose_mul_fac (m : ℕ) :
    2 ^ m * ∏ t ∈ Finset.range m, (2 * m + 2 * t + 1) =
      (4 * m).choose (2 * m) * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprod : (2 * m + 1) * ∏ t ∈ Finset.range (m + 1), (2 * (m + 1) + 2 * t + 1) =
        (∏ t ∈ Finset.range m, (2 * m + 2 * t + 1)) * (4 * m + 1) * (4 * m + 3) := by
      have h1 : ∏ t ∈ Finset.range (m + 1), (2 * (m + 1) + 2 * t + 1) =
          (∏ t ∈ Finset.range m, (2 * m + 2 * t + 3)) * (4 * m + 3) := by
        rw [Finset.prod_range_succ]
        congr 1
        · apply Finset.prod_congr rfl; intro t _; ring
        · ring
      rw [h1]
      have h2 : (2 * m + 1) * ∏ t ∈ Finset.range m, (2 * m + 2 * t + 3) =
          (∏ t ∈ Finset.range m, (2 * m + 2 * t + 1)) * (4 * m + 1) := by
        have hstep := Finset.prod_range_succ' (fun t => 2 * m + 2 * t + 1) m
        have hstep2 := Finset.prod_range_succ (fun t => 2 * m + 2 * t + 1) m
        have heq : ∏ t ∈ Finset.range m, (2 * m + 2 * (t + 1) + 1) =
            ∏ t ∈ Finset.range m, (2 * m + 2 * t + 3) := by
          apply Finset.prod_congr rfl; intro t _; ring
        rw [heq] at hstep
        linarith [hstep, hstep2]
      calc (2 * m + 1) * ((∏ t ∈ Finset.range m, (2 * m + 2 * t + 3)) * (4 * m + 3))
          = ((2 * m + 1) * ∏ t ∈ Finset.range m, (2 * m + 2 * t + 3)) * (4 * m + 3) := by ring
        _ = (∏ t ∈ Finset.range m, (2 * m + 2 * t + 1)) * (4 * m + 1) * (4 * m + 3) := by rw [h2]
    have hchoose : (2 * m + 1) * ((4 * (m + 1)).choose (2 * (m + 1)) * (m + 1).factorial) =
        2 * (4 * m + 1) * (4 * m + 3) * ((4 * m).choose (2 * m) * m.factorial) := by
      have hfac1 : (4 * (m + 1)).choose (2 * (m + 1)) * (2 * (m + 1)).factorial * (2 * (m + 1)).factorial =
          (4 * (m + 1)).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show 2 * (m + 1) ≤ 4 * (m + 1) by omega)
        have hsub : 4 * (m + 1) - 2 * (m + 1) = 2 * (m + 1) := by omega
        rwa [hsub] at h
      have hfac0 : (4 * m).choose (2 * m) * (2 * m).factorial * (2 * m).factorial = (4 * m).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
        have hsub : 4 * m - 2 * m = 2 * m := by omega
        rwa [hsub] at h
      have hpos : 0 < (2 * (m + 1)).factorial * (2 * (m + 1)).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have h4 : (4 * (m + 1)).factorial =
          (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial := by
        have : 4 * (m + 1) = 4 * m + 4 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have h2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hm1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      calc (2 * m + 1) * ((4 * (m + 1)).choose (2 * (m + 1)) * (m + 1).factorial) *
              ((2 * (m + 1)).factorial * (2 * (m + 1)).factorial)
          = (2 * m + 1) * (m + 1).factorial *
              ((4 * (m + 1)).choose (2 * (m + 1)) * (2 * (m + 1)).factorial * (2 * (m + 1)).factorial) := by ring
        _ = (2 * m + 1) * ((m + 1) * m.factorial) * (4 * (m + 1)).factorial := by rw [hfac1, hm1]
        _ = (2 * m + 1) * ((m + 1) * m.factorial) *
              ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial) := by rw [h4]
        _ = 2 * (4 * m + 1) * (4 * m + 3) * m.factorial *
              ((2 * m + 2) * (2 * m + 1)) * ((2 * m + 2) * (2 * m + 1)) * (4 * m).factorial := by ring
        _ = 2 * (4 * m + 1) * (4 * m + 3) * m.factorial *
              ((2 * m + 2) * (2 * m + 1)) * ((2 * m + 2) * (2 * m + 1)) *
              ((4 * m).choose (2 * m) * (2 * m).factorial * (2 * m).factorial) := by rw [hfac0]
        _ = 2 * (4 * m + 1) * (4 * m + 3) * ((4 * m).choose (2 * m) * m.factorial) *
              (((2 * m + 2) * (2 * m + 1) * (2 * m).factorial) *
               ((2 * m + 2) * (2 * m + 1) * (2 * m).factorial)) := by ring
        _ = 2 * (4 * m + 1) * (4 * m + 3) * ((4 * m).choose (2 * m) * m.factorial) *
              ((2 * (m + 1)).factorial * (2 * (m + 1)).factorial) := by rw [← h2]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * m + 1 by omega)
    calc (2 * m + 1) * (2 ^ (m + 1) * ∏ t ∈ Finset.range (m + 1), (2 * (m + 1) + 2 * t + 1))
        = 2 ^ (m + 1) * ((2 * m + 1) * ∏ t ∈ Finset.range (m + 1), (2 * (m + 1) + 2 * t + 1)) := by ring
      _ = 2 ^ (m + 1) * ((∏ t ∈ Finset.range m, (2 * m + 2 * t + 1)) * (4 * m + 1) * (4 * m + 3)) := by rw [hprod]
      _ = 2 * (4 * m + 1) * (4 * m + 3) * (2 ^ m * ∏ t ∈ Finset.range m, (2 * m + 2 * t + 1)) := by rw [pow_succ]; ring
      _ = 2 * (4 * m + 1) * (4 * m + 3) * ((4 * m).choose (2 * m) * m.factorial) := by rw [ih]
      _ = (2 * m + 1) * ((4 * (m + 1)).choose (2 * (m + 1)) * (m + 1).factorial) := by rw [← hchoose]

private lemma c50_not_only_prime_pow_one (x q : ℕ) (hq : q.Prime) (hx : q < x)
    (hpf : ∀ p, p.Prime → p ∣ x → p = q) (hnsq : ¬ q ^ 2 ∣ x) : False := by
  have hx1 : x ≠ 1 := by have := hq.two_le; omega
  have hp1 : x.minFac.Prime := Nat.minFac_prime hx1
  have hd1 : x.minFac ∣ x := Nat.minFac_dvd x
  have heq1 : x.minFac = q := hpf x.minFac hp1 hd1
  rw [heq1] at hd1
  rcases hd1 with ⟨y, rfl⟩
  have hy1 : y ≠ 1 := by intro hy; rw [hy, mul_one] at hx; omega
  have hp2 : y.minFac.Prime := Nat.minFac_prime hy1
  have hd2 : y.minFac ∣ q * y := dvd_mul_of_dvd_right (Nat.minFac_dvd y) q
  have heq2 : y.minFac = q := hpf y.minFac hp2 hd2
  have hqy : q ∣ y := heq2 ▸ Nat.minFac_dvd y
  rcases hqy with ⟨z, rfl⟩
  exact hnsq ⟨z, by ring⟩

private lemma c50_toy_central_i345 (n i j : ℕ) (hi3 : 3 ≤ i) (hi5 : i ≤ 5) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hn : n = 2 * j ∨ n = 2 * j + 1 := by omega
  by_contra hno
  push Not at hno
  set b := if n = 2 * j then 2 * j - 1 else 2 * j + 1
  have hb_odd : Odd b := by
    rcases hn with rfl | rfl
    · simp only [b, ↓reduceIte]; exact ⟨j - 1, by omega⟩
    · simp only [b, show ¬ (2 * j + 1 = 2 * j) by omega, ↓reduceIte]; exact ⟨j, by omega⟩
  have hb_le : b ≤ n := by
    rcases hn with rfl | rfl
    · simp only [b, ↓reduceIte]; omega
    · simp only [b, show ¬ (2 * j + 1 = 2 * j) by omega, ↓reduceIte]; omega
  have hb_ge : 2 * j - 1 ≤ b := by
    rcases hn with rfl | rfl
    · simp only [b, ↓reduceIte]; omega
    · simp only [b, show ¬ (2 * j + 1 = 2 * j) by omega, ↓reduceIte]; omega
  have hnb : n - 1 ≤ b := by
    rcases hn with rfl | rfl
    · simp only [b, ↓reduceIte]; omega
    · simp only [b, show ¬ (2 * j + 1 = 2 * j) by omega, ↓reduceIte]; omega
  by_cases hi_eq3 : i = 3
  · subst hi_eq3
    have hb_mem : b ∈ Finset.Ioc (n - 3) n := by simp only [Finset.mem_Ioc]; omega
    apply c50_not_only_prime_pow_one b 3 Nat.prime_three (by omega)
    · intro p hp hpb
      have hle3 : p ≤ 3 := by
        by_contra hgt
        exact c48_odd_Ioc_not_dvd_gt n 3 j b p (by omega) hij hn hno hb_mem hb_odd hp (by omega) hpb
      have hne2 : p ≠ 2 := by
        rintro rfl; rcases hb_odd with ⟨k, hk⟩; rcases hpb with ⟨r, hr⟩; omega
      have h2 := hp.two_le
      omega
    · exact c48_odd_Ioc_not_sq_dvd_self n 3 j b (by omega) hij hn hno hb_mem hb_odd Nat.prime_three
  · have hi45 : i = 4 ∨ i = 5 := by omega
    have hb2_odd : Odd (b - 2) := by rcases hb_odd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have hb_mem : b ∈ Finset.Ioc (n - i) n := by simp only [Finset.mem_Ioc]; omega
    have hb2_mem : b - 2 ∈ Finset.Ioc (n - i) n := by simp only [Finset.mem_Ioc]; omega
    have hex : ∃ x, x ∈ Finset.Ioc (n - i) n ∧ Odd x ∧ 5 < x ∧ ¬ 3 ∣ x := by
      by_cases h3 : 3 ∣ b
      · refine ⟨b - 2, hb2_mem, hb2_odd, by omega, ?_⟩
        intro h3'; rcases h3 with ⟨u, hu⟩; rcases h3' with ⟨v, hv⟩; omega
      · exact ⟨b, hb_mem, hb_odd, by omega, h3⟩
    rcases hex with ⟨x, hx_mem, hx_odd, hx5, hx3⟩
    apply c50_not_only_prime_pow_one x 5 Nat.prime_five hx5
    · intro p hp hpx
      have hlei : p ≤ i := by
        by_contra hgt
        exact c48_odd_Ioc_not_dvd_gt n i j x p hi3 hij hn hno hx_mem hx_odd hp (by omega) hpx
      have hne2 : p ≠ 2 := by
        rintro rfl; rcases hx_odd with ⟨k, hk⟩; rcases hpx with ⟨r, hr⟩; omega
      have hne3 : p ≠ 3 := by rintro rfl; exact hx3 hpx
      have hne4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      have h2 := hp.two_le
      omega
    · rcases hi45 with rfl | rfl
      · intro hsq
        have h5 : 5 ∣ x := dvd_trans ⟨5, by ring⟩ hsq
        exact c48_odd_Ioc_not_dvd_gt n 4 j x 5 hi3 hij hn hno hx_mem hx_odd Nat.prime_five (by omega) h5
      · exact c48_odd_Ioc_not_sq_dvd_self n 5 j x hi3 hij hn hno hx_mem hx_odd Nat.prime_five

private def c50_oddPrimeCount (x : ℕ) : ℕ := ((Finset.Icc 3 x).filter Nat.Prime).card

private lemma c50_oddPrimeCount_le_mod6 (x : ℕ) : 3 * c50_oddPrimeCount x ≤ x + 3 := by
  unfold c50_oddPrimeCount
  have hsub : (Finset.Icc 3 x).filter Nat.Prime ⊆
      insert 3 ((Finset.Icc 5 x).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hp ⊢
    by_cases h3 : p = 3
    · left; exact h3
    · right
      have hne4 : p ≠ 4 := by rintro rfl; exact absurd hp.2 (by decide)
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hcard1 : ((Finset.Icc 3 x).filter Nat.Prime).card ≤
      1 + ((Finset.Icc 5 x).filter Nat.Prime).card := by
    calc ((Finset.Icc 3 x).filter Nat.Prime).card
        ≤ (insert 3 ((Finset.Icc 5 x).filter Nat.Prime)).card := Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.Icc 5 x).filter Nat.Prime).card := by
          have := Finset.card_insert_le 3 ((Finset.Icc 5 x).filter Nat.Prime); omega
  have hcard5 : ((Finset.Icc 5 x).filter Nat.Prime).card ≤ x / 3 := by
    have hinj : ((Finset.Icc 5 x).filter Nat.Prime).card ≤ (Finset.Icc 1 (x / 3)).card := by
      apply Finset.card_le_card_of_injOn (fun p => p / 3)
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        omega
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp hq
        have hp2 : p % 2 = 1 := by
          have hne : p ≠ 2 := by omega
          have hnd : ¬ 2 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp hd).symm
          omega
        have hq2 : q % 2 = 1 := by
          have hne : q ≠ 2 := by omega
          have hnd : ¬ 2 ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.2).mp hd).symm
          omega
        have hp3 : p % 3 ≠ 0 := by
          have hne : p ≠ 3 := by omega
          intro h0
          exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.2).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hq3 : q % 3 ≠ 0 := by
          have hne : q ≠ 3 := by omega
          intro h0
          exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.2).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        dsimp only at hpq
        omega
    rw [Nat.card_Icc] at hinj
    omega
  omega

private lemma c50_oddPrimeCount_le_five (x : ℕ) : 5 * c50_oddPrimeCount x ≤ x + 835 := by
  have hB : c50_oddPrimeCount 500 ≤ 167 := by
    have := c50_oddPrimeCount_le_mod6 500; omega
  by_cases hx : x ≤ 500
  · have hmono : c50_oddPrimeCount x ≤ c50_oddPrimeCount 500 := by
      unfold c50_oddPrimeCount
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hx))
    omega
  · push Not at hx
    set S_all := (Finset.Icc 3 x).filter Nat.Prime
    set S_lo := (Finset.Icc 3 500).filter Nat.Prime
    set S_hi := (Finset.Ioc 500 x).filter Nat.Prime
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hunion : S_all = S_lo ∪ S_hi := by
      ext p; simp only [S_all, S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨h3, hpx⟩, hp⟩
        by_cases h500 : p ≤ 500
        · left; exact ⟨⟨h3, h500⟩, hp⟩
        · right; exact ⟨⟨by omega, hpx⟩, hp⟩
      · rintro (⟨⟨h3, h500⟩, hp⟩ | ⟨⟨h500, hpx⟩, hp⟩)
        · exact ⟨⟨h3, by omega⟩, hp⟩
        · exact ⟨⟨by omega, hpx⟩, hp⟩
    have hcard : c50_oddPrimeCount x = c50_oddPrimeCount 500 + S_hi.card := by
      unfold c50_oddPrimeCount
      rw [show (Finset.Icc 3 x).filter Nat.Prime = S_all from rfl,
          show (Finset.Icc 3 500).filter Nat.Prime = S_lo from rfl,
          hunion, Finset.card_union_of_disjoint hdisj]
    have hpow : 12 ^ (5 * S_hi.card) ≤ 12 ^ x := by
      have h1 : 12 ^ 5 ≤ 500 ^ 2 := by decide
      have h2 : (12 ^ 5) ^ S_hi.card ≤ (500 ^ 2) ^ S_hi.card := Nat.pow_le_pow_left h1 _
      have h3 : 500 ^ S_hi.card ≤ ∏ p ∈ S_hi, p := by
        calc 500 ^ S_hi.card = ∏ _p ∈ S_hi, 500 := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S_hi, p := by
              apply Finset.prod_le_prod
              intro p hp
              simp only [S_hi, Finset.mem_filter, Finset.mem_Ioc] at hp; omega
      have h4 : (∏ p ∈ S_hi, p) ≤ ∏ p ∈ (Finset.Iic x).filter Nat.Prime, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          simp only [S_hi, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Iic] at hp ⊢
          exact ⟨hp.1.2, hp.2⟩
        · intro p hp _
          simp only [Finset.mem_filter] at hp; exact hp.2.one_le
      calc 12 ^ (5 * S_hi.card) = (12 ^ 5) ^ S_hi.card := by rw [pow_mul]
        _ ≤ (500 ^ 2) ^ S_hi.card := h2
        _ = (500 ^ S_hi.card) ^ 2 := by rw [← pow_mul, mul_comm 2, pow_mul]
        _ ≤ (∏ p ∈ S_hi, p) ^ 2 := Nat.pow_le_pow_left h3 2
        _ ≤ (∏ p ∈ (Finset.Iic x).filter Nat.Prime, p) ^ 2 := Nat.pow_le_pow_left h4 2
        _ ≤ 12 ^ x := c43_primorial_sq_le_twelve_pow x
    have hle : 5 * S_hi.card ≤ x := (Nat.pow_le_pow_iff_right (show 1 < 12 by omega)).mp hpow
    omega

private lemma c50_odd_ap_sum_val_erase_le (p a m r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (_ha : 1 ≤ a) (hr : r < m)
    (hmax : ∀ t < m, padicValNat p (a + 2 * t) ≤ padicValNat p (a + 2 * r)) :
    ∑ t ∈ (Finset.range m).erase r, padicValNat p (a + 2 * t) ≤ padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  have hsplit : (Finset.range m).erase r = Finset.range r ∪ Finset.Ioo r m := by
    ext t; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]; omega
  have hdisj : Disjoint (Finset.range r) (Finset.Ioo r m) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioo] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hcop : ∀ v : ℕ, Nat.Coprime (p ^ v) 2 := fun v =>
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left v
  have hle_left : ∑ t ∈ Finset.range r, padicValNat p (a + 2 * t) ≤
      ∑ t ∈ Finset.range r, padicValNat p (r - t) := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_range] at ht
    set v := padicValNat p (a + 2 * t)
    have hd1 : p ^ v ∣ a + 2 * t := pow_padicValNat_dvd
    have hd2 : p ^ v ∣ a + 2 * r :=
      dvd_trans (Nat.pow_dvd_pow p (hmax t (by omega))) pow_padicValNat_dvd
    have hadd : (a + 2 * t) + 2 * (r - t) = a + 2 * r := by omega
    have hd3 : p ^ v ∣ 2 * (r - t) := (Nat.dvd_add_right hd1).mp (hadd ▸ hd2)
    have hd4 : p ^ v ∣ r - t := (hcop v).dvd_of_dvd_mul_left hd3
    exact (padicValNat_dvd_iff_le (by omega)).mp hd4
  have hle_right : ∑ t ∈ Finset.Ioo r m, padicValNat p (a + 2 * t) ≤
      ∑ t ∈ Finset.Ioo r m, padicValNat p (t - r) := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_Ioo] at ht
    set v := padicValNat p (a + 2 * t)
    have hd1 : p ^ v ∣ a + 2 * t := pow_padicValNat_dvd
    have hd2 : p ^ v ∣ a + 2 * r :=
      dvd_trans (Nat.pow_dvd_pow p (hmax t (by omega))) pow_padicValNat_dvd
    have hadd : (a + 2 * r) + 2 * (t - r) = a + 2 * t := by omega
    have hd3 : p ^ v ∣ 2 * (t - r) := (Nat.dvd_add_right hd2).mp (hadd ▸ hd1)
    have hd4 : p ^ v ∣ t - r := (hcop v).dvd_of_dvd_mul_left hd3
    exact (padicValNat_dvd_iff_le (by omega)).mp hd4
  have hsum_left : ∑ t ∈ Finset.range r, padicValNat p (r - t) = padicValNat p r.factorial := by
    have hbij : ∑ t ∈ Finset.range r, padicValNat p (r - t) =
        ∑ d ∈ Finset.Icc 1 r, padicValNat p d := by
      apply Finset.sum_nbij (fun t => r - t)
      · intro t ht; simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢; omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_range] at hx hy
        dsimp only at hxy; omega
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        exact ⟨r - d, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro t _; rfl
    rw [hbij, ← c48_padicValNat_finset_prod p hp (Finset.Icc 1 r)
      (fun x hx => by simp only [Finset.mem_Icc] at hx; omega), c49_prod_Icc_eq_factorial]
  have hsum_right : ∑ t ∈ Finset.Ioo r m, padicValNat p (t - r) =
      padicValNat p (m - 1 - r).factorial := by
    have hbij : ∑ t ∈ Finset.Ioo r m, padicValNat p (t - r) =
        ∑ d ∈ Finset.Icc 1 (m - 1 - r), padicValNat p d := by
      apply Finset.sum_nbij (fun t => t - r)
      · intro t ht; simp only [Finset.mem_Ioo, Finset.mem_Icc] at ht ⊢; omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_Ioo] at hx hy
        dsimp only at hxy; omega
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        exact ⟨r + d, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro t _; rfl
    rw [hbij, ← c48_padicValNat_finset_prod p hp (Finset.Icc 1 (m - 1 - r))
      (fun x hx => by simp only [Finset.mem_Icc] at hx; omega), c49_prod_Icc_eq_factorial]
  have hdvd : r.factorial * (m - 1 - r).factorial ∣ m.factorial := by
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add r (m - 1 - r)
    have h2 : r + (m - 1 - r) = m - 1 := by omega
    rw [h2] at h1
    exact dvd_trans h1 (Nat.factorial_dvd_factorial (by omega))
  have hmul : padicValNat p (r.factorial * (m - 1 - r).factorial) ≤ padicValNat p m.factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero m)).mp (dvd_trans pow_padicValNat_dvd hdvd)
  rw [padicValNat.mul (Nat.factorial_ne_zero r) (Nat.factorial_ne_zero _)] at hmul
  omega

private lemma c51_central_step_ineq (m n a t : ℕ) (ht : t < m) (hn : 4 * m + 2 ≤ n)
    (ha : n + 1 ≤ a + 2 * m) :
    (2 * m + 2 * t + 1) * n ≤ 4 * m * (a + 2 * t) := by
  nlinarith

private lemma c51_sixteen_pow_le_choose (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * (4 * m).choose (2 * m) := by
  have hsum : ∑ k ∈ Finset.range (4 * m + 1), (4 * m).choose k = 2 ^ (4 * m) :=
    Nat.sum_range_choose (4 * m)
  have hle : ∑ k ∈ Finset.range (4 * m + 1), (4 * m).choose k ≤
      ∑ _k ∈ Finset.range (4 * m + 1), (4 * m).choose (2 * m) := by
    apply Finset.sum_le_sum
    intro k _
    have h := Nat.choose_le_middle k (4 * m)
    simpa [show 4 * m / 2 = 2 * m by omega] using h
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have h16 : (16 : ℕ) ^ m = 2 ^ (4 * m) := by
    rw [pow_mul]
    norm_num
  omega

private lemma c51_choose_two_mul_add_one_le_four_pow (m : ℕ) :
    (2 * m + 1).choose m ≤ 4 ^ m := by
  have h1 : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
      omega
    calc (2 * m + 1).choose m + (2 * m + 1).choose (m + 1)
        = ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k := by
          rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k :=
          Finset.sum_le_sum_of_subset hsub
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h
    exact h
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

private lemma c51_oddPrimeCount_mono {a b : ℕ} (h : a ≤ b) :
    c50_oddPrimeCount a ≤ c50_oddPrimeCount b := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans h⟩, hp.2⟩

private lemma c51_nat_prod_dvd_of_coprime {S : Finset ℕ} {f : ℕ → ℕ} {N : ℕ}
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ S, f p ∣ N) :
    (∏ p ∈ S, f p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ p ∈ s, f p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop a (Finset.mem_insert_self a s) p (Finset.mem_insert_of_mem hp)
          (fun heq => ha (by rw [heq]; exact hp))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp q hq => hcop p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma c51_two_pow_mul_odd_prime_pow_le_fac (m i : ℕ) :
    2 ^ padicValNat 2 m.factorial *
      ∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p m.factorial ≤ m.factorial := by
  have hfac_ne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hdvd : 2 ^ padicValNat 2 m.factorial *
      ∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p m.factorial ∣ m.factorial := by
    have hcop_prod : Nat.Coprime (2 ^ padicValNat 2 m.factorial)
        (∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p m.factorial) := by
      apply Nat.Coprime.prod_right
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      exact ((Nat.coprime_primes Nat.prime_two hp.2).2 (by omega)).pow _ _
    apply hcop_prod.mul_dvd_of_dvd_of_dvd
    · exact pow_padicValNat_dvd
    · apply c51_nat_prod_dvd_of_coprime
      · intro p hp q hq hpq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp hq
        exact ((Nat.coprime_primes hp.2 hq.2).2 hpq).pow _ _
      · intro p _
        exact pow_padicValNat_dvd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hfac_ne) hdvd

private lemma c51_odd_ap_prod_le_bound (n i m a : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hodd : ∀ t < m, Odd (a + 2 * t))
    (hle_n : ∀ t < m, a + 2 * t ≤ n)
    (hgt : ∀ t < m, ∀ p, p.Prime → i < p → ¬ p ∣ a + 2 * t) :
    2 ^ padicValNat 2 m.factorial * (∏ t ∈ Finset.range m, (a + 2 * t)) ≤
      n ^ c50_oddPrimeCount (min i (Nat.sqrt n)) *
      (∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p) *
      m.factorial := by
  set P := ∏ t ∈ Finset.range m, (a + 2 * t)
  have hP_pos : 0 < P := Finset.prod_pos (fun t _ => by omega)
  have hP_ne : P ≠ 0 := Nat.ne_of_gt hP_pos
  have hP_odd : Odd P := by
    have h2 : ¬ 2 ∣ P := by
      intro h2d
      obtain ⟨t, ht, h2t⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h2d
      rw [Finset.mem_range] at ht
      obtain ⟨k, hk⟩ := hodd t ht
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hsub : P.primeFactors ⊆ (Finset.Icc 3 i).filter Nat.Prime := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ P := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨k, hk⟩ := hP_odd
      omega
    have hpi : p ≤ i := by
      by_contra hnot
      have hlt : i < p := Nat.lt_of_not_ge hnot
      obtain ⟨t, ht, hpt⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hdvd
      rw [Finset.mem_range] at ht
      exact hgt t ht p hpr hlt hpt
    have hp3 : 3 ≤ p := by
      have := hpr.two_le
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpi⟩, hpr⟩
  have hP_eq : P = ∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p P := by
    have h1 : P = ∏ p ∈ P.primeFactors, p ^ P.factorization p := by
      have h := (Nat.prod_factorization_pow_eq_self hP_ne).symm
      simpa [Finsupp.prod, Nat.support_factorization] using h
    have h2 : ∏ p ∈ P.primeFactors, p ^ P.factorization p =
        ∏ p ∈ P.primeFactors, p ^ padicValNat p P := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_def P (Nat.prime_of_mem_primeFactors hp)]
    have h3 : ∏ p ∈ P.primeFactors, p ^ padicValNat p P =
        ∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p P := by
      apply Finset.prod_subset hsub
      intro p hp_mem hpnot
      have hpr : p.Prime := (Finset.mem_filter.mp hp_mem).2
      have hzero : P.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff]
        exact hpnot
      rw [Nat.factorization_def P hpr] at hzero
      simp [hzero]
    exact h1.trans (h2.trans h3)
  have hinj : Set.InjOn (fun t => a + 2 * t) (Finset.range m : Set ℕ) := by
    intro x _ y _ hxy
    dsimp only at hxy
    omega
  have hP_term_le : ∀ p ∈ (Finset.Icc 3 i).filter Nat.Prime,
      p ^ padicValNat p P ≤
        (if p ≤ Nat.sqrt n then n else p) * p ^ padicValNat p m.factorial := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hpr : p.Prime := hp.2
    have hp2 : p ≠ 2 := by omega
    have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image (Finset.range m)
      (fun t => padicValNat p (a + 2 * t)) hne
    have hr : r < m := Finset.mem_range.mp hr_mem
    have hval_sum : padicValNat p P = ∑ t ∈ Finset.range m, padicValNat p (a + 2 * t) := by
      have hP_img : P = ∏ x ∈ (Finset.range m).image (fun t => a + 2 * t), x := by
        rw [Finset.prod_image (f := fun x => x) (fun x hx y hy hxy => hinj hx hy hxy)]
      rw [hP_img, c48_padicValNat_finset_prod p hpr _ (by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        omega)]
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
    have hsplit : padicValNat p P =
        padicValNat p (a + 2 * r) + ∑ t ∈ (Finset.range m).erase r, padicValNat p (a + 2 * t) := by
      rw [hval_sum, ← Finset.add_sum_erase _ _ hr_mem]
    have herase : ∑ t ∈ (Finset.range m).erase r, padicValNat p (a + 2 * t) ≤
        padicValNat p m.factorial :=
      c50_odd_ap_sum_val_erase_le p a m r hpr hp2 ha hr
        (fun t ht => hr_max t (Finset.mem_range.mpr ht))
    have hpow_split : p ^ padicValNat p P ≤
        p ^ padicValNat p (a + 2 * r) * p ^ padicValNat p m.factorial := by
      rw [hsplit, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpr.pos herase)
    have hlead : p ^ padicValNat p (a + 2 * r) ≤ if p ≤ Nat.sqrt n then n else p := by
      split_ifs with hle_sq
      · exact (Nat.le_of_dvd (by omega) pow_padicValNat_dvd).trans (hle_n r hr)
      · have hnsq : n < p ^ 2 := by
          have h1 : n < (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
          have h2 : Nat.sqrt n + 1 ≤ p := by omega
          calc n < (Nat.sqrt n + 1) ^ 2 := h1
            _ ≤ p ^ 2 := Nat.pow_le_pow_left h2 2
        have hv1 : padicValNat p (a + 2 * r) ≤ 1 := by
          by_contra hnot
          have hge2 : 2 ≤ padicValNat p (a + 2 * r) := by omega
          have hd2 : p ^ 2 ∣ a + 2 * r :=
            (Nat.pow_dvd_pow p hge2).trans pow_padicValNat_dvd
          have hle2 : p ^ 2 ≤ a + 2 * r := Nat.le_of_dvd (by omega) hd2
          have := hle_n r hr
          omega
        calc p ^ padicValNat p (a + 2 * r) ≤ p ^ 1 := Nat.pow_le_pow_right hpr.pos hv1
          _ = p := pow_one p
    exact hpow_split.trans (Nat.mul_le_mul_right _ hlead)
  have hP_le : P ≤
      (∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, (if p ≤ Nat.sqrt n then n else p)) *
      (∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p m.factorial) := by
    rw [hP_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod hP_term_le
  have hsplit_if : ∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, (if p ≤ Nat.sqrt n then n else p) =
      n ^ c50_oddPrimeCount (min i (Nat.sqrt n)) *
      ∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p := by
    rw [Finset.prod_ite]
    have hS1 : ((Finset.Icc 3 i).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n) =
        (Finset.Icc 3 (min i (Nat.sqrt n))).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      tauto
    have hS2 : ((Finset.Icc 3 i).filter Nat.Prime).filter (fun p => ¬ p ≤ Nat.sqrt n) =
        (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, not_le]
      tauto
    rw [hS1, hS2, Finset.prod_const]
    rfl
  rw [hsplit_if] at hP_le
  calc 2 ^ padicValNat 2 m.factorial * P
      ≤ 2 ^ padicValNat 2 m.factorial *
          ((n ^ c50_oddPrimeCount (min i (Nat.sqrt n)) *
            ∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p) *
           ∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p m.factorial) :=
        Nat.mul_le_mul_left _ hP_le
    _ = n ^ c50_oddPrimeCount (min i (Nat.sqrt n)) *
          (∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p) *
          (2 ^ padicValNat 2 m.factorial *
            ∏ p ∈ (Finset.Icc 3 i).filter Nat.Prime, p ^ padicValNat p m.factorial) := by ring
    _ ≤ n ^ c50_oddPrimeCount (min i (Nat.sqrt n)) *
          (∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p) *
          m.factorial :=
        Nat.mul_le_mul_left _ (c51_two_pow_mul_odd_prime_pow_le_fac m i)

private lemma c51_central_master_ineq (n i j : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1)
    (hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j)) :
    (4 * n) ^ (i / 2) ≤ 2 * (i / 2) * (4 * (i / 2) + 1) * (i / 2) ^ (i / 2) *
      n ^ c50_oddPrimeCount (min i (Nat.sqrt n)) *
      ∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p := by
  set m := i / 2
  have hm : 1 ≤ m := by omega
  have hn_lo : 4 * m + 2 ≤ n := by omega
  set a := if n % 2 = 0 then n - 2 * m + 1 else n - 2 * m + 2
  have ha1 : 1 ≤ a := by
    dsimp only [a]; split_ifs <;> omega
  have ha_ge : n + 1 ≤ a + 2 * m := by
    dsimp only [a]; split_ifs <;> omega
  have hodd : ∀ t < m, Odd (a + 2 * t) := by
    intro t ht
    apply Nat.odd_iff.mpr
    dsimp only [a]; split_ifs <;> omega
  have hle_n : ∀ t < m, a + 2 * t ≤ n := by
    intro t ht
    dsimp only [a]; split_ifs <;> omega
  have hmem : ∀ t < m, a + 2 * t ∈ Finset.Ioc (n - i) n := by
    intro t ht
    rw [Finset.mem_Ioc]
    dsimp only [a]; split_ifs <;> omega
  have hgt : ∀ t < m, ∀ p, p.Prime → i < p → ¬ p ∣ a + 2 * t := by
    intro t ht p hp hpi
    exact c48_odd_Ioc_not_dvd_gt n i j (a + 2 * t) p hi hij hn hno (hmem t ht) (hodd t ht) hp hpi
  set A := ∏ t ∈ Finset.range m, (2 * m + 2 * t + 1)
  set P := ∏ t ∈ Finset.range m, (a + 2 * t)
  set k := c50_oddPrimeCount (min i (Nat.sqrt n))
  set Q := ∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p
  have hstep : A * n ^ m ≤ (4 * m) ^ m * P := by
    have hprod : ∏ t ∈ Finset.range m, ((2 * m + 2 * t + 1) * n) ≤
        ∏ t ∈ Finset.range m, (4 * m * (a + 2 * t)) := by
      apply Finset.prod_le_prod
      intro t ht
      exact c51_central_step_ineq m n a t (Finset.mem_range.mp ht) hn_lo ha_ge
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
    exact hprod
  have h16 := c51_sixteen_pow_le_choose m
  have hdf := c50_double_fac_eq_choose_mul_fac m
  have h2fac := c49_two_pow_le_two_mul_padicValNat_fac m hm
  have hap := c51_odd_ap_prod_le_bound n i m a hm ha1 hodd hle_n hgt
  have hmul : (8 ^ m * m.factorial) * (4 * n) ^ m ≤
      (8 ^ m * m.factorial) * (2 * m * (4 * m + 1) * m ^ m * n ^ k * Q) := by
    calc (8 ^ m * m.factorial) * (4 * n) ^ m
        = 2 ^ m * (16 ^ m * m.factorial) * n ^ m := by
          rw [mul_pow]
          have h32 : (8 : ℕ) ^ m * 4 ^ m = 2 ^ m * 16 ^ m := by
            rw [← mul_pow, ← mul_pow]; norm_num
          calc (8 ^ m * m.factorial) * (4 ^ m * n ^ m)
              = (8 ^ m * 4 ^ m) * m.factorial * n ^ m := by ring
            _ = (2 ^ m * 16 ^ m) * m.factorial * n ^ m := by rw [h32]
            _ = 2 ^ m * (16 ^ m * m.factorial) * n ^ m := by ring
      _ ≤ 2 ^ m * (((4 * m + 1) * (4 * m).choose (2 * m)) * m.factorial) * n ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h16))
      _ = 2 ^ m * (4 * m + 1) * ((4 * m).choose (2 * m) * m.factorial) * n ^ m := by ring
      _ = 2 ^ m * (4 * m + 1) * (2 ^ m * A) * n ^ m := by rw [← hdf]
      _ = 2 ^ m * (2 ^ m * (4 * m + 1) * (A * n ^ m)) := by ring
      _ ≤ (2 * m * 2 ^ padicValNat 2 m.factorial) *
            (2 ^ m * (4 * m + 1) * ((4 * m) ^ m * P)) :=
          Nat.mul_le_mul h2fac (Nat.mul_le_mul_left _ hstep)
      _ = 2 * m * (4 * m + 1) * (2 ^ m * (4 * m) ^ m) * (2 ^ padicValNat 2 m.factorial * P) := by ring
      _ ≤ 2 * m * (4 * m + 1) * (2 ^ m * (4 * m) ^ m) * (n ^ k * Q * m.factorial) :=
          Nat.mul_le_mul_left _ hap
      _ = (8 ^ m * m.factorial) * (2 * m * (4 * m + 1) * m ^ m * n ^ k * Q) := by
          have h8 : 2 ^ m * (4 * m) ^ m = 8 ^ m * m ^ m := by
            rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
          rw [h8]
          ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by positivity) (Nat.factorial_pos m))

private lemma c51_primorial_gt_sqrt_le (n i : ℕ) (hge : (i / 2) ^ 2 ≤ n) :
    ∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p ≤
      (i / 2 + 1) * 4 ^ (i / 2) := by
  set m := i / 2
  have hm_le_sq : m ≤ Nat.sqrt n := by
    by_contra hnot
    have hlt : Nat.sqrt n + 1 ≤ m := by omega
    have h1 : n < (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
    have h2 : (Nat.sqrt n + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hlt 2
    omega
  set S := (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p)
  have hsplit : ∏ p ∈ S, p ≤ (m + 1) * ∏ p ∈ S.erase (m + 1), p := by
    by_cases hmem : m + 1 ∈ S
    · rw [Finset.mul_prod_erase S (fun p => p) hmem]
    · rw [Finset.erase_eq_of_notMem hmem]
      exact Nat.le_mul_of_pos_left _ (by omega)
  have hdvd : ∏ p ∈ S.erase (m + 1), p ∣ (2 * m + 1).choose m := by
    apply c51_nat_prod_dvd_of_coprime
    · intro p hp q hq hpq
      simp only [S, Finset.mem_erase, Finset.mem_filter] at hp hq
      exact (Nat.coprime_primes hp.2.2.1 hq.2.2.1).2 hpq
    · intro p hp
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpr : p.Prime := hp.2.2.1
      have hpm1 : m + 1 < p := by omega
      have hple : p ≤ 2 * m + 1 := by omega
      have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at hch
      have hpfac : p ∣ (2 * m + 1).factorial := Nat.dvd_factorial hpr.pos hple
      rw [← hch] at hpfac
      have hnd1 : ¬ p ∣ (m + 1).factorial := by
        rw [hpr.dvd_factorial]; omega
      have hnd2 : ¬ p ∣ m.factorial := by
        rw [hpr.dvd_factorial]; omega
      rcases hpr.dvd_mul.mp hpfac with h1 | h2
      · rcases hpr.dvd_mul.mp h1 with hc | hf
        · exact hc
        · exact absurd hf hnd2
      · exact absurd h2 hnd1
  have hprod_le : ∏ p ∈ S.erase (m + 1), p ≤ 4 ^ m :=
    (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd).trans
      (c51_choose_two_mul_add_one_le_four_pow m)
  exact hsplit.trans (Nat.mul_le_mul_left _ hprod_le)

private lemma c51_erdos699_central_ge_m_sq (n i j : ℕ) (hi : 20000 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1) (hge : (i / 2) ^ 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno_ex
  have hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j) := by
    intro p hp hpi hdvd
    exact hno_ex ⟨p, hp, hpi, hdvd⟩
  set m := i / 2
  have hm : 10000 ≤ m := by omega
  have hn_pos : 0 < n := by
    have : 1 ≤ m ^ 2 := by nlinarith
    omega
  set k := c50_oddPrimeCount (min i (Nat.sqrt n))
  have hk_le : k ≤ c50_oddPrimeCount i := c51_oddPrimeCount_mono (min_le_left i (Nat.sqrt n))
  have hk5 : 5 * c50_oddPrimeCount i ≤ i + 835 := c50_oddPrimeCount_le_five i
  have hk_bound : 2 * k + 4 ≤ m := by omega
  have hmast := c51_central_master_ineq n i j (by omega) hij hn hno
  have hQ := c51_primorial_gt_sqrt_le n i hge
  set C := 2 * m * (4 * m + 1) * (m + 1)
  have h1 : 4 ^ m * n ^ m ≤ 4 ^ m * (C * m ^ m * n ^ k) := by
    calc 4 ^ m * n ^ m = (4 * n) ^ m := (mul_pow 4 n m).symm
      _ ≤ 2 * m * (4 * m + 1) * m ^ m * n ^ k * ((m + 1) * 4 ^ m) :=
          hmast.trans (Nat.mul_le_mul_left _ hQ)
      _ = 4 ^ m * (C * m ^ m * n ^ k) := by ring
  have h2 : n ^ m ≤ C * m ^ m * n ^ k :=
    Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h3 : n ^ (2 * m) ≤ C ^ 2 * n ^ (m + 2 * k) := by
    have hm2 : (m ^ m) ^ 2 = (m ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hnk : (n ^ k) ^ 2 = n ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc n ^ (2 * m) = (n ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (C * m ^ m * n ^ k) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = C ^ 2 * (m ^ 2) ^ m * n ^ (2 * k) := by rw [mul_pow, mul_pow, hm2, hnk]
      _ ≤ C ^ 2 * n ^ m * n ^ (2 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge m))
      _ = C ^ 2 * n ^ (m + 2 * k) := by rw [pow_add]; ring
  have h4 : n ^ (m + 2 * k) * n ^ 4 ≤ n ^ (m + 2 * k) * C ^ 2 := by
    calc n ^ (m + 2 * k) * n ^ 4 = n ^ (m + 2 * k + 4) := (pow_add n _ 4).symm
      _ ≤ n ^ (2 * m) := Nat.pow_le_pow_right hn_pos (by omega)
      _ ≤ C ^ 2 * n ^ (m + 2 * k) := h3
      _ = n ^ (m + 2 * k) * C ^ 2 := mul_comm _ _
  have h5 : n ^ 4 ≤ C ^ 2 :=
    Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos hn_pos)
  have h6 : m ^ 8 ≤ C ^ 2 := by
    calc m ^ 8 = (m ^ 2) ^ 4 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hge 4
      _ ≤ C ^ 2 := h5
  have hC_lt : C < m ^ 4 := by
    have ha : 4 * m + 1 ≤ 5 * m := by omega
    have hb : m + 1 ≤ 2 * m := by omega
    calc C = 2 * m * (4 * m + 1) * (m + 1) := rfl
      _ ≤ 2 * m * (5 * m) * (2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      _ = 20 * m ^ 3 := by ring
      _ < 10000 * m ^ 3 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by omega))
      _ ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
      _ = m ^ 4 := by ring
  have hC2_lt : C ^ 2 < m ^ 8 := by
    calc C ^ 2 < (m ^ 4) ^ 2 := Nat.pow_lt_pow_left hC_lt (by decide)
      _ = m ^ 8 := by ring
  omega

private lemma c51_central_sq_ineq (n i j : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1)
    (hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j)) :
    n ^ (2 * (i / 2)) ≤ 12 * (2 * (i / 2) * (4 * (i / 2) + 1)) ^ 2 *
      (9 * (i / 2) ^ 2) ^ (i / 2) * n ^ (2 * c50_oddPrimeCount (min i (Nat.sqrt n))) := by
  set m := i / 2
  set k := c50_oddPrimeCount (min i (Nat.sqrt n))
  set Q := ∏ p ∈ (Finset.Icc 3 i).filter (fun p => p.Prime ∧ Nat.sqrt n < p), p
  have hmast := c51_central_master_ineq n i j hi hij hn hno
  have hQ_le : Q ≤ ∏ p ∈ (Finset.Iic i).filter Nat.Prime, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at hp ⊢
      exact ⟨hp.1.2, hp.2.1⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_le
  have hQ2 : Q ^ 2 ≤ 12 * 16 ^ m * 9 ^ m := by
    calc Q ^ 2 ≤ (∏ p ∈ (Finset.Iic i).filter Nat.Prime, p) ^ 2 := Nat.pow_le_pow_left hQ_le 2
      _ ≤ 12 ^ i := c43_primorial_sq_le_twelve_pow i
      _ ≤ 12 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 12 * (16 * 9) ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
      _ = 12 * 16 ^ m * 9 ^ m := by rw [mul_pow]; ring
  have hsq : 16 ^ m * n ^ (2 * m) ≤
      16 ^ m * (12 * (2 * m * (4 * m + 1)) ^ 2 * (9 * m ^ 2) ^ m * n ^ (2 * k)) := by
    have hm2 : (m ^ m) ^ 2 = (m ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hnk : (n ^ k) ^ 2 = n ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc 16 ^ m * n ^ (2 * m)
        = ((4 * n) ^ m) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have h16 : (4 : ℕ) ^ (m * 2) = 16 ^ m := by rw [mul_comm, pow_mul]; norm_num
          rw [h16, mul_comm m 2]
      _ ≤ (2 * m * (4 * m + 1) * m ^ m * n ^ k * Q) ^ 2 := Nat.pow_le_pow_left hmast 2
      _ = (2 * m * (4 * m + 1)) ^ 2 * (m ^ 2) ^ m * n ^ (2 * k) * Q ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hm2, hnk]
      _ ≤ (2 * m * (4 * m + 1)) ^ 2 * (m ^ 2) ^ m * n ^ (2 * k) * (12 * 16 ^ m * 9 ^ m) :=
          Nat.mul_le_mul_left _ hQ2
      _ = 16 ^ m * (12 * (2 * m * (4 * m + 1)) ^ 2 * (9 ^ m * (m ^ 2) ^ m) * n ^ (2 * k)) := by ring
      _ = 16 ^ m * (12 * (2 * m * (4 * m + 1)) ^ 2 * (9 * m ^ 2) ^ m * n ^ (2 * k)) := by
          rw [← mul_pow]
  exact Nat.le_of_mul_le_mul_left hsq (by positivity)

private lemma c51_poly_lt_two_pow (m : ℕ) (hm : 10000 ≤ m) :
    12 * (2 * m * (4 * m + 1)) ^ 2 < 2 ^ (m / 20) := by
  have hind : ∀ u, 60 ≤ u → 10000 * (21 * u) ^ 4 < 2 ^ u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => norm_num
    | succ u hu ih =>
      have h1 : 6 * (u + 1) ≤ 7 * u := by omega
      have h2 : 6 ^ 4 * (u + 1) ^ 4 ≤ 2 * 6 ^ 4 * u ^ 4 := by
        calc 6 ^ 4 * (u + 1) ^ 4 = (6 * (u + 1)) ^ 4 := by ring
          _ ≤ (7 * u) ^ 4 := Nat.pow_le_pow_left h1 4
          _ = 2401 * u ^ 4 := by ring
          _ ≤ 2 * 6 ^ 4 * u ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
      have h3 : (u + 1) ^ 4 ≤ 2 * u ^ 4 := by
        have h2' : 6 ^ 4 * (u + 1) ^ 4 ≤ 6 ^ 4 * (2 * u ^ 4) := by
          calc 6 ^ 4 * (u + 1) ^ 4 ≤ 2 * 6 ^ 4 * u ^ 4 := h2
            _ = 6 ^ 4 * (2 * u ^ 4) := by ring
        exact Nat.le_of_mul_le_mul_left h2' (by norm_num)
      calc 10000 * (21 * (u + 1)) ^ 4
          = 10000 * 21 ^ 4 * (u + 1) ^ 4 := by ring
        _ ≤ 10000 * 21 ^ 4 * (2 * u ^ 4) := Nat.mul_le_mul_left _ h3
        _ = 2 * (10000 * (21 * u) ^ 4) := by ring
        _ < 2 * 2 ^ u := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (u + 1) := by rw [pow_succ']
  set u := m / 20
  have hu : 60 ≤ u := by omega
  have hmu : m ≤ 21 * u := by omega
  have h4m : 4 * m + 1 ≤ 5 * (21 * u) := by omega
  calc 12 * (2 * m * (4 * m + 1)) ^ 2
      ≤ 12 * (2 * (21 * u) * (5 * (21 * u))) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hmu) h4m) 2)
    _ = 1200 * (21 * u) ^ 4 := by ring
    _ ≤ 10000 * (21 * u) ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
    _ < 2 ^ u := hind u hu

private lemma c51_pow_six_le_nine_pow (q : ℕ) (hq : 10 ≤ q) :
    (q + 1) ^ 6 ≤ 9 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have h1 : 11 * (q + 2) ≤ 12 * (q + 1) := by omega
    have h2 : 11 ^ 6 * (q + 2) ^ 6 ≤ 11 ^ 6 * (9 * (q + 1) ^ 6) := by
      calc 11 ^ 6 * (q + 2) ^ 6 = (11 * (q + 2)) ^ 6 := by ring
        _ ≤ (12 * (q + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
        _ = 12 ^ 6 * (q + 1) ^ 6 := by ring
        _ ≤ (9 * 11 ^ 6) * (q + 1) ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 11 ^ 6 * (9 * (q + 1) ^ 6) := by ring
    have hstep : (q + 2) ^ 6 ≤ 9 * (q + 1) ^ 6 :=
      Nat.le_of_mul_le_mul_left h2 (by norm_num)
    calc (q + 1 + 1) ^ 6 = (q + 2) ^ 6 := by ring
      _ ≤ 9 * (q + 1) ^ 6 := hstep
      _ ≤ 9 * 9 ^ q := Nat.mul_le_mul_left 9 ih
      _ = 9 ^ (q + 1) := by rw [pow_succ']

private lemma c51_quad_le_three_pow (q : ℕ) (hq : 20 ≤ q) :
    225 * (q + 1) ^ 2 ≤ 3 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have h1 : (q + 2) ^ 2 ≤ 3 * (q + 1) ^ 2 := by nlinarith
    calc 225 * (q + 1 + 1) ^ 2 = 225 * (q + 2) ^ 2 := by ring
      _ ≤ 3 * (225 * (q + 1) ^ 2) := by omega
      _ ≤ 3 * 3 ^ q := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (q + 1) := by rw [pow_succ']

private lemma c51_two_pow_mul_nine_pow_le_sixteen_pow (d : ℕ) :
    2 ^ (d / 2) * 9 ^ d ≤ 16 ^ d := by
  have hd : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm
  calc 2 ^ (d / 2) * 9 ^ d
      = 2 ^ (d / 2) * 9 ^ (2 * (d / 2) + d % 2) := by rw [← hd]
    _ = (2 * 9 ^ 2) ^ (d / 2) * 9 ^ (d % 2) := by rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ (16 ^ 2) ^ (d / 2) * 16 ^ (d % 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
    _ = 16 ^ (2 * (d / 2) + d % 2) := by rw [pow_add, pow_mul]
    _ = 16 ^ d := by rw [← hd]

private lemma c51_band_2a (n m k : ℕ) (hm : 10000 ≤ m) (hn_lo : m ^ 2 ≤ 4 * n) (hn_hi : n < m ^ 2)
    (hk : 3 * k ≤ Nat.sqrt n + 3)
    (hineq : n ^ (2 * m) ≤ 12 * (2 * m * (4 * m + 1)) ^ 2 * (9 * m ^ 2) ^ m * n ^ (2 * k)) :
    False := by
  set P := 12 * (2 * m * (4 * m + 1)) ^ 2
  have hn_ge : 2 * 46656 ≤ n := by
    have : 10000 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
    omega
  have hsq_le : Nat.sqrt n ≤ m := by
    by_contra hnot
    have h1 : m + 1 ≤ Nat.sqrt n := by omega
    have h2 : (m + 1) ^ 2 ≤ n := (Nat.pow_le_pow_left h1 2).trans (by rw [sq]; exact Nat.sqrt_le n)
    nlinarith
  have hk6 : 6 * k ≤ 2 * m + 6 := by omega
  have h1 : n ^ m * n ^ m ≤ n ^ m * (P * 36 ^ m * n ^ (2 * k)) := by
    calc n ^ m * n ^ m = n ^ (2 * m) := by rw [← pow_add, two_mul]
      _ ≤ P * (9 * m ^ 2) ^ m * n ^ (2 * k) := hineq
      _ ≤ P * (36 * n) ^ m * n ^ (2 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m))
      _ = n ^ m * (P * 36 ^ m * n ^ (2 * k)) := by rw [mul_pow]; ring
  have h2 : n ^ m ≤ P * 36 ^ m * n ^ (2 * k) :=
    Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))
  have h3 : n ^ (2 * m + 6) * n ^ (m - 6) ≤
      n ^ (2 * m + 6) * (P ^ 3 * 46656 ^ 6 * 46656 ^ (m - 6)) := by
    calc n ^ (2 * m + 6) * n ^ (m - 6) = n ^ (3 * m) := by
          rw [← pow_add]; congr 1; omega
      _ = (n ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ (P * 36 ^ m * n ^ (2 * k)) ^ 3 := Nat.pow_le_pow_left h2 3
      _ = P ^ 3 * (36 ^ 3) ^ m * n ^ (6 * k) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have h36 : 36 ^ (m * 3) = (36 ^ 3) ^ m := by rw [mul_comm, pow_mul]
          rw [h36, show 2 * k * 3 = 6 * k by omega]
      _ ≤ P ^ 3 * 46656 ^ m * n ^ (2 * m + 6) := by
          have h46 : (36 : ℕ) ^ 3 = 46656 := by norm_num
          rw [h46]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk6)
      _ = n ^ (2 * m + 6) * (P ^ 3 * 46656 ^ 6 * 46656 ^ (m - 6)) := by
          have hm6 : 46656 ^ m = 46656 ^ 6 * 46656 ^ (m - 6) := by
            rw [← pow_add]; congr 1; omega
          rw [hm6]; ring
  have h4 : n ^ (m - 6) ≤ P ^ 3 * 46656 ^ 6 * 46656 ^ (m - 6) :=
    Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega))
  have h5 : 2 ^ (m - 6) * 46656 ^ (m - 6) ≤ (P ^ 3 * 46656 ^ 6) * 46656 ^ (m - 6) := by
    calc 2 ^ (m - 6) * 46656 ^ (m - 6) = (2 * 46656) ^ (m - 6) := (mul_pow _ _ _).symm
      _ ≤ n ^ (m - 6) := Nat.pow_le_pow_left hn_ge _
      _ ≤ (P ^ 3 * 46656 ^ 6) * 46656 ^ (m - 6) := h4
  have h6 : 2 ^ (m - 6) ≤ P ^ 3 * 46656 ^ 6 :=
    Nat.le_of_mul_le_mul_right h5 (by positivity)
  have hP := c51_poly_lt_two_pow m hm
  have hP3 : P ^ 3 < 2 ^ (3 * (m / 20)) := by
    calc P ^ 3 < (2 ^ (m / 20)) ^ 3 := Nat.pow_lt_pow_left hP (by decide)
      _ = 2 ^ (3 * (m / 20)) := by rw [← pow_mul, mul_comm]
  have hlt : P ^ 3 * 46656 ^ 6 < 2 ^ (m - 6) := by
    calc P ^ 3 * 46656 ^ 6 < 2 ^ (3 * (m / 20)) * 46656 ^ 6 :=
          Nat.mul_lt_mul_of_pos_right hP3 (by norm_num)
      _ ≤ 2 ^ (3 * (m / 20)) * 2 ^ 100 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ (3 * (m / 20) + 100) := (pow_add 2 _ 100).symm
      _ ≤ 2 ^ (m - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma c51_band_2b (n m k : ℕ) (hm : 10000 ≤ m) (hn_hi : 4 * n < m ^ 2) (hm3 : m ^ 3 ≤ n ^ 2)
    (hk : 3 * k ≤ Nat.sqrt n + 3)
    (hineq : n ^ (2 * m) ≤ 12 * (2 * m * (4 * m + 1)) ^ 2 * (9 * m ^ 2) ^ m * n ^ (2 * k)) :
    False := by
  set P := 12 * (2 * m * (4 * m + 1)) ^ 2
  have hn_ge : 2 * 729 ≤ n := by
    by_contra hnot
    have h1 : n ^ 2 < (2 * 729) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have h2 : (2 * 729) ^ 2 < 10000 ^ 3 := by norm_num
    have h3 : 10000 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
    omega
  have h2sq : 2 * Nat.sqrt n < m := by
    by_contra hnot
    have h1 : m ≤ 2 * Nat.sqrt n := by omega
    have h2 : m ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
    nlinarith
  have hk6 : 6 * k ≤ m + 6 := by omega
  have hcube : n ^ (5 * m + 6) * n ^ (m - 6) ≤
      n ^ (5 * m + 6) * (P ^ 3 * 729 ^ 6 * 729 ^ (m - 6)) := by
    have h9 : ((9 : ℕ) ^ m) ^ 3 = 729 ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hm6 : ((m ^ 2) ^ m) ^ 3 = (m ^ 3) ^ (2 * m) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have h9m : ((9 * m ^ 2) ^ m) ^ 3 = 729 ^ m * (m ^ 3) ^ (2 * m) := by
      rw [mul_pow, mul_pow, h9, hm6]
    have hnk : (n ^ (2 * k)) ^ 3 = n ^ (6 * k) := by
      rw [← pow_mul]; congr 1; ring
    calc n ^ (5 * m + 6) * n ^ (m - 6) = n ^ (6 * m) := by
          rw [← pow_add]; congr 1; omega
      _ = (n ^ (2 * m)) ^ 3 := by rw [← pow_mul]; congr 1; omega
      _ ≤ (P * (9 * m ^ 2) ^ m * n ^ (2 * k)) ^ 3 := Nat.pow_le_pow_left hineq 3
      _ = P ^ 3 * ((9 * m ^ 2) ^ m) ^ 3 * (n ^ (2 * k)) ^ 3 := by ring
      _ = P ^ 3 * 729 ^ m * (m ^ 3) ^ (2 * m) * n ^ (6 * k) := by
          rw [h9m, hnk]; ring
      _ ≤ P ^ 3 * 729 ^ m * (n ^ 2) ^ (2 * m) * n ^ (m + 6) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm3 (2 * m)))
            (Nat.pow_le_pow_right (by omega) hk6)
      _ = n ^ (5 * m + 6) * (P ^ 3 * 729 ^ 6 * 729 ^ (m - 6)) := by
          have hn4 : (n ^ 2) ^ (2 * m) * n ^ (m + 6) = n ^ (5 * m + 6) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          have h729 : 729 ^ m = 729 ^ 6 * 729 ^ (m - 6) := by
            rw [← pow_add]; congr 1; omega
          rw [h729]
          calc P ^ 3 * (729 ^ 6 * 729 ^ (m - 6)) * (n ^ 2) ^ (2 * m) * n ^ (m + 6)
              = ((n ^ 2) ^ (2 * m) * n ^ (m + 6)) * (P ^ 3 * 729 ^ 6 * 729 ^ (m - 6)) := by ring
            _ = n ^ (5 * m + 6) * (P ^ 3 * 729 ^ 6 * 729 ^ (m - 6)) := by rw [hn4]
  have h4 : n ^ (m - 6) ≤ P ^ 3 * 729 ^ 6 * 729 ^ (m - 6) :=
    Nat.le_of_mul_le_mul_left hcube (Nat.pow_pos (by omega))
  have h5 : 2 ^ (m - 6) * 729 ^ (m - 6) ≤ (P ^ 3 * 729 ^ 6) * 729 ^ (m - 6) := by
    calc 2 ^ (m - 6) * 729 ^ (m - 6) = (2 * 729) ^ (m - 6) := (mul_pow _ _ _).symm
      _ ≤ n ^ (m - 6) := Nat.pow_le_pow_left hn_ge _
      _ ≤ (P ^ 3 * 729 ^ 6) * 729 ^ (m - 6) := h4
  have h6 : 2 ^ (m - 6) ≤ P ^ 3 * 729 ^ 6 :=
    Nat.le_of_mul_le_mul_right h5 (by positivity)
  have hP := c51_poly_lt_two_pow m hm
  have hP3 : P ^ 3 < 2 ^ (3 * (m / 20)) := by
    calc P ^ 3 < (2 ^ (m / 20)) ^ 3 := Nat.pow_lt_pow_left hP (by decide)
      _ = 2 ^ (3 * (m / 20)) := by rw [← pow_mul, mul_comm]
  have hlt : P ^ 3 * 729 ^ 6 < 2 ^ (m - 6) := by
    calc P ^ 3 * 729 ^ 6 < 2 ^ (3 * (m / 20)) * 729 ^ 6 :=
          Nat.mul_lt_mul_of_pos_right hP3 (by norm_num)
      _ ≤ 2 ^ (3 * (m / 20)) * 2 ^ 100 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ (3 * (m / 20) + 100) := (pow_add 2 _ 100).symm
      _ ≤ 2 ^ (m - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma c51_band_2c (n m k : ℕ) (hm : 10000 ≤ m) (hn2 : n ^ 2 < m ^ 3) (hn9 : 9 * m ≤ n)
    (hk : 3 * k ≤ Nat.sqrt n + 3)
    (hineq : n ^ (2 * m) ≤ 12 * (2 * m * (4 * m + 1)) ^ 2 * (9 * m ^ 2) ^ m * n ^ (2 * k)) :
    False := by
  set P := 12 * (2 * m * (4 * m + 1)) ^ 2
  have hcancel : (9 * m ^ 2) ^ m * 9 ^ m ≤ (9 * m ^ 2) ^ m * (P * n ^ (2 * k)) := by
    have h81 : 9 * (9 * m ^ 2) ≤ n ^ 2 := by nlinarith
    calc (9 * m ^ 2) ^ m * 9 ^ m = (9 * (9 * m ^ 2)) ^ m := by
          rw [← mul_pow, mul_comm (9 * m ^ 2) 9]
      _ ≤ (n ^ 2) ^ m := Nat.pow_le_pow_left h81 m
      _ = n ^ (2 * m) := by rw [← pow_mul]
      _ ≤ P * (9 * m ^ 2) ^ m * n ^ (2 * k) := hineq
      _ = (9 * m ^ 2) ^ m * (P * n ^ (2 * k)) := by ring
  have h9m : 9 ^ m ≤ P * n ^ (2 * k) :=
    Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))
  set q := Nat.sqrt (Nat.sqrt m)
  have h100 : 100 ≤ Nat.sqrt m := by
    by_contra hnot
    have h1 : Nat.sqrt m + 1 ≤ 100 := by omega
    have hlt : m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
    have hle : (Nat.sqrt m + 1) ^ 2 ≤ 100 ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hq10 : 10 ≤ q := by
    by_contra hnot
    have h1 : q + 1 ≤ 10 := by omega
    have hlt : Nat.sqrt m < (q + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
    have hle : (q + 1) ^ 2 ≤ 10 ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hq4 : q ^ 4 ≤ m := by
    have hq2 : q ^ 2 ≤ Nat.sqrt m := by rw [sq]; exact Nat.sqrt_le (Nat.sqrt m)
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left hq2 2
      _ ≤ m := by rw [sq]; exact Nat.sqrt_le m
  have hm_lt : m < (q + 1) ^ 4 := by
    have hsq_lt : Nat.sqrt m + 1 ≤ (q + 1) ^ 2 := by
      have h : Nat.sqrt m < (q + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
      omega
    calc m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
      _ ≤ ((q + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hsq_lt 2
      _ = (q + 1) ^ 4 := by ring
  have hn_lt : n < (q + 1) ^ 6 := by
    have hn2_lt : n ^ 2 < ((q + 1) ^ 6) ^ 2 := by
      calc n ^ 2 < m ^ 3 := hn2
        _ ≤ ((q + 1) ^ 4) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt hm_lt) 3
        _ = ((q + 1) ^ 6) ^ 2 := by ring
    by_contra hnot
    have hle : ((q + 1) ^ 6) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hsqn_lt : Nat.sqrt n < (q + 1) ^ 3 := by
    have h1 : (Nat.sqrt n) ^ 2 < ((q + 1) ^ 3) ^ 2 := by
      calc (Nat.sqrt n) ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
        _ < (q + 1) ^ 6 := hn_lt
        _ = ((q + 1) ^ 3) ^ 2 := by ring
    by_contra hnot
    have hle : ((q + 1) ^ 3) ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hn_le_9q : n ≤ 9 ^ q := (Nat.le_of_lt hn_lt).trans (c51_pow_six_le_nine_pow q hq10)
  have hq_cube : 20 * ((q + 1) ^ 3 + 3) ≤ 27 * q ^ 3 := by
    have hq2 : 10 * q ^ 2 ≤ q ^ 3 := by
      calc 10 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq10
        _ = q ^ 3 := by ring
    have hq1 : 60 * q + 80 ≤ 10 * q ^ 2 := by nlinarith
    have hexp : 20 * ((q + 1) ^ 3 + 3) = 20 * q ^ 3 + 60 * q ^ 2 + 60 * q + 80 := by ring
    omega
  have hexp_le : 2 * k * q + m / 10 ≤ m := by
    have h1 : 30 * (2 * k * q) ≤ 27 * m := by
      calc 30 * (2 * k * q) = 20 * (3 * k) * q := by ring
        _ ≤ 20 * ((q + 1) ^ 3 + 3) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_left 20 (by omega))
        _ ≤ (27 * q ^ 3) * q := Nat.mul_le_mul_right q hq_cube
        _ = 27 * q ^ 4 := by ring
        _ ≤ 27 * m := Nat.mul_le_mul_left 27 hq4
    omega
  have hfinal : 9 ^ (2 * k * q) * 9 ^ (m / 10) ≤ 9 ^ (2 * k * q) * P := by
    calc 9 ^ (2 * k * q) * 9 ^ (m / 10) = 9 ^ (2 * k * q + m / 10) := (pow_add 9 _ _).symm
      _ ≤ 9 ^ m := Nat.pow_le_pow_right (by decide) hexp_le
      _ ≤ P * n ^ (2 * k) := h9m
      _ ≤ P * (9 ^ q) ^ (2 * k) := Nat.mul_le_mul_left P (Nat.pow_le_pow_left hn_le_9q _)
      _ = 9 ^ (2 * k * q) * P := by rw [← pow_mul, mul_comm q (2 * k), mul_comm]
  have hleP : 9 ^ (m / 10) ≤ P := Nat.le_of_mul_le_mul_left hfinal (by positivity)
  have hP := c51_poly_lt_two_pow m hm
  have h29 : 2 ^ (m / 20) ≤ 9 ^ (m / 10) := by
    calc 2 ^ (m / 20) ≤ 9 ^ (m / 20) := Nat.pow_le_pow_left (by decide) _
      _ ≤ 9 ^ (m / 10) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma c51_band_2d (n m k : ℕ) (hm : 10000 ≤ m) (hn_lo : 4 * m + 2 ≤ n) (hn_hi : n < 9 * m)
    (hk : 3 * k ≤ Nat.sqrt n + 3)
    (hineq : n ^ (2 * m) ≤ 12 * (2 * m * (4 * m + 1)) ^ 2 * (9 * m ^ 2) ^ m * n ^ (2 * k)) :
    False := by
  set P := 12 * (2 * m * (4 * m + 1)) ^ 2
  have hcancel : (m ^ 2) ^ m * 16 ^ m ≤ (m ^ 2) ^ m * (P * 9 ^ m * n ^ (2 * k)) := by
    have h16 : 16 * m ^ 2 ≤ n ^ 2 := by nlinarith
    calc (m ^ 2) ^ m * 16 ^ m = (16 * m ^ 2) ^ m := by
          rw [← mul_pow, mul_comm (m ^ 2) 16]
      _ ≤ (n ^ 2) ^ m := Nat.pow_le_pow_left h16 m
      _ = n ^ (2 * m) := by rw [← pow_mul]
      _ ≤ P * (9 * m ^ 2) ^ m * n ^ (2 * k) := hineq
      _ = (m ^ 2) ^ m * (P * 9 ^ m * n ^ (2 * k)) := by rw [mul_pow]; ring
  have h16m : 16 ^ m ≤ P * 9 ^ m * n ^ (2 * k) :=
    Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (Nat.pow_pos (by omega)))
  set s := Nat.sqrt m
  have hs100 : 100 ≤ s := by
    by_contra hnot
    have h1 : s + 1 ≤ 100 := by omega
    have hlt : m < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
    have hle : (s + 1) ^ 2 ≤ 100 ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hs2 : s ^ 2 ≤ m := by rw [sq]; exact Nat.sqrt_le m
  have hm_lt : m < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
  set q1 := s / 5
  have hq20 : 20 ≤ q1 := by omega
  have hs_lt : s + 1 ≤ 5 * (q1 + 1) := by omega
  have hn_lt : n < 225 * (q1 + 1) ^ 2 := by
    have h1 : (s + 1) ^ 2 ≤ (5 * (q1 + 1)) ^ 2 := Nat.pow_le_pow_left hs_lt 2
    calc n < 9 * m := hn_hi
      _ < 9 * (s + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hm_lt (by decide)
      _ ≤ 9 * (5 * (q1 + 1)) ^ 2 := Nat.mul_le_mul_left 9 h1
      _ = 225 * (q1 + 1) ^ 2 := by ring
  have hn_le_3q : n ≤ 3 ^ q1 := (Nat.le_of_lt hn_lt).trans (c51_quad_le_three_pow q1 hq20)
  have hsqn_lt : Nat.sqrt n < 3 * (s + 1) := by
    have h1 : (Nat.sqrt n) ^ 2 < (3 * (s + 1)) ^ 2 := by
      calc (Nat.sqrt n) ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
        _ < 9 * m := hn_hi
        _ < 9 * (s + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hm_lt (by decide)
        _ = (3 * (s + 1)) ^ 2 := by ring
    by_contra hnot
    have hle : (3 * (s + 1)) ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hk_le : k ≤ s + 1 := by omega
  set e := 2 * k * q1
  have he_bound : 2 * e + m / 10 ≤ m := by
    have h1 : 10 * (2 * e) ≤ 9 * m := by
      calc 10 * (2 * e) = 8 * k * (5 * q1) := by ring
        _ ≤ 8 * (s + 1) * s := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk_le) (by omega)
        _ = 8 * s ^ 2 + 8 * s := by ring
        _ ≤ 9 * s ^ 2 := by nlinarith
        _ ≤ 9 * m := Nat.mul_le_mul_left 9 hs2
    omega
  set d := m - 2 * e
  have hmd : m = 2 * e + d := by omega
  have hstep1 : 16 ^ (2 * e) * 16 ^ d ≤ 16 ^ (2 * e) * (P * 9 ^ d) := by
    have h9e : (9 : ℕ) ^ (2 * e) = (9 ^ 2) ^ e := pow_mul 9 2 e
    have h3e : (3 ^ q1) ^ (2 * k) = 3 ^ e := by rw [← pow_mul, mul_comm q1 (2 * k)]
    have h243 : (9 ^ 2) ^ e * 3 ^ e = 243 ^ e := by rw [← mul_pow]; norm_num
    have h256 : (256 : ℕ) ^ e = 16 ^ (2 * e) := by
      rw [show (16 : ℕ) ^ (2 * e) = (16 ^ 2) ^ e from pow_mul 16 2 e]
      norm_num
    calc 16 ^ (2 * e) * 16 ^ d = 16 ^ m := by rw [← pow_add, ← hmd]
      _ ≤ P * 9 ^ m * n ^ (2 * k) := h16m
      _ ≤ P * 9 ^ m * (3 ^ q1) ^ (2 * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le_3q _)
      _ = P * 9 ^ d * (9 ^ (2 * e) * (3 ^ q1) ^ (2 * k)) := by rw [hmd, pow_add]; ring
      _ = P * 9 ^ d * 243 ^ e := by rw [h9e, h3e, h243]
      _ ≤ P * 9 ^ d * 256 ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) e)
      _ = 16 ^ (2 * e) * (P * 9 ^ d) := by rw [h256]; ring
  have h16d : 16 ^ d ≤ P * 9 ^ d := Nat.le_of_mul_le_mul_left hstep1 (by positivity)
  have h2d : 2 ^ (d / 2) * 9 ^ d ≤ P * 9 ^ d :=
    (c51_two_pow_mul_nine_pow_le_sixteen_pow d).trans h16d
  have hleP : 2 ^ (d / 2) ≤ P := Nat.le_of_mul_le_mul_right h2d (by positivity)
  have hP := c51_poly_lt_two_pow m hm
  have hpow_le : 2 ^ (m / 20) ≤ 2 ^ (d / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma c51_erdos699_central_ge_20000 (n i j : ℕ) (hi : 20000 ≤ i) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hn : n = 2 * j ∨ n = 2 * j + 1 := by omega
  by_cases hge : (i / 2) ^ 2 ≤ n
  · exact c51_erdos699_central_ge_m_sq n i j hi hij hn hge
  · by_contra hno_ex
    have hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j) := by
      intro p hp hpi hdvd
      exact hno_ex ⟨p, hp, hpi, hdvd⟩
    set m := i / 2
    have hm : 10000 ≤ m := by omega
    have hlt_m2 : n < m ^ 2 := by omega
    have hn_ge_4m : 4 * m + 2 ≤ n := by omega
    set k := c50_oddPrimeCount (min i (Nat.sqrt n))
    have hk : 3 * k ≤ Nat.sqrt n + 3 := by
      have h1 : k ≤ c50_oddPrimeCount (Nat.sqrt n) :=
        c51_oddPrimeCount_mono (min_le_right i (Nat.sqrt n))
      have h2 := c50_oddPrimeCount_le_mod6 (Nat.sqrt n)
      omega
    have hineq := c51_central_sq_ineq n i j (by omega) hij hn hno
    by_cases h2a : m ^ 2 ≤ 4 * n
    · exact c51_band_2a n m k hm h2a hlt_m2 hk hineq
    · by_cases h2b : m ^ 3 ≤ n ^ 2
      · exact c51_band_2b n m k hm (by omega) h2b hk hineq
      · by_cases h2c : 9 * m ≤ n
        · exact c51_band_2c n m k hm (by omega) h2c hk hineq
        · exact c51_band_2d n m k hm hn_ge_4m (by omega) hk hineq

private lemma c51_card_dvd_odd_ap_le (a m d : ℕ) (hd : 1 ≤ d) (hd2 : d % 2 = 1) :
    ((Finset.range m).filter (fun t => d ∣ a + 2 * t)).card ≤ (m - 1) / d + 1 := by
  set S := (Finset.range m).filter (fun t => d ∣ a + 2 * t)
  by_cases hne : S.Nonempty
  · set t0 := S.min' hne
    have ht0_mem : t0 ∈ S := Finset.min'_mem S hne
    have ht0_dvd : d ∣ a + 2 * t0 := (Finset.mem_filter.mp ht0_mem).2
    have hcop : Nat.Coprime d 2 := by
      rw [Nat.coprime_comm, Nat.coprime_two_left]
      exact Nat.odd_iff.mpr hd2
    have hsub : S ⊆ (Finset.range ((m - 1) / d + 1)).image (fun u => t0 + d * u) := by
      intro t ht
      have ht_lt : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have ht_dvd : d ∣ a + 2 * t := (Finset.mem_filter.mp ht).2
      have ht0_le : t0 ≤ t := Finset.min'_le S t ht
      have hdiff_eq : a + 2 * t0 + 2 * (t - t0) = a + 2 * t := by omega
      have h2diff : d ∣ 2 * (t - t0) := (Nat.dvd_add_right ht0_dvd).mp (hdiff_eq ▸ ht_dvd)
      have hdiff : d ∣ t - t0 := hcop.dvd_of_dvd_mul_left h2diff
      obtain ⟨u, hu⟩ := hdiff
      have hu_lt : u < (m - 1) / d + 1 := by
        have hdu : d * u ≤ m - 1 := by omega
        have hdiv : u ≤ (m - 1) / d := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          linarith
        omega
      exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu_lt, by omega⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma c51_exists_odd_ap_not_dvd_finset (a m : ℕ) (D : Finset ℕ)
    (hodd : ∀ d ∈ D, 1 ≤ d ∧ d % 2 = 1)
    (hsum : ∑ d ∈ D, ((m - 1) / d + 1) < m) :
    ∃ t < m, ∀ d ∈ D, ¬ d ∣ a + 2 * t := by
  set U := D.biUnion (fun d => (Finset.range m).filter (fun t => d ∣ a + 2 * t))
  have hU_card : U.card < (Finset.range m).card := by
    calc U.card ≤ ∑ d ∈ D, ((Finset.range m).filter (fun t => d ∣ a + 2 * t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ D, ((m - 1) / d + 1) := Finset.sum_le_sum fun d hd =>
          c51_card_dvd_odd_ap_le a m d (hodd d hd).1 (hodd d hd).2
      _ < m := hsum
      _ = (Finset.range m).card := (Finset.card_range m).symm
  obtain ⟨t, ht_mem, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_card
  refine ⟨t, Finset.mem_range.mp ht_mem, fun d hd hdvd => ht_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨ht_mem, hdvd⟩⟩

private lemma c51_odd_ap_not_smooth_of_bound (x : ℕ) (hx0 : x ≠ 0)
    (S : Finset ℕ) (e : ℕ → ℕ)
    (hSpos : ∀ p ∈ S, 1 ≤ p)
    (hpf : ∀ p, p.Prime → p ∣ x → p ∈ S)
    (hexp : ∀ p ∈ S, p.Prime → ¬ p ^ (e p + 1) ∣ x)
    (hprod : ∏ p ∈ S, p ^ e p < x) :
    False := by
  have hsub : x.primeFactors ⊆ S := by
    intro p hp
    exact hpf p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hfac_le : ∀ p ∈ x.primeFactors, x.factorization p ≤ e p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_contra hgt
    have hge : e p + 1 ≤ x.factorization p := by omega
    have hd : p ^ (e p + 1) ∣ x := (Nat.pow_dvd_pow p hge).trans (Nat.ordProj_dvd x p)
    exact hexp p (hsub hp) hpr hd
  have hx_le : x ≤ ∏ p ∈ S, p ^ e p := by
    have h1 : x = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hx0).symm
    have h2 : ∏ p ∈ x.primeFactors, p ^ x.factorization p ≤ ∏ p ∈ x.primeFactors, p ^ e p := by
      apply Finset.prod_le_prod
      intro p hp
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hfac_le p hp)
    have h3 : ∏ p ∈ x.primeFactors, p ^ e p ≤ ∏ p ∈ S, p ^ e p := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
      intro p hp _
      exact Nat.one_le_pow _ _ (hSpos p hp)
    exact h1.le.trans (h2.trans h3)
  omega

private lemma c51_toy_central_i6_16 (n i j : ℕ) (hi6 : 6 ≤ i) (hi16 : i ≤ 16) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno_ex
  have hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j) :=
    fun p hp hpi hdvd => hno_ex ⟨p, hp, hpi, hdvd⟩
  have hn : n = 2 * j ∨ n = 2 * j + 1 := by omega
  set m := i / 2
  set a := if n % 2 = 0 then n - 2 * m + 1 else n - 2 * m + 2
  have hmem : ∀ t < m, a + 2 * t ∈ Finset.Ioc (n - i) n := by
    intro t ht; rw [Finset.mem_Ioc]; dsimp only [a]; split_ifs <;> omega
  have hodd : ∀ t < m, Odd (a + 2 * t) := by
    intro t ht; apply Nat.odd_iff.mpr; dsimp only [a]; split_ifs <;> omega
  have hgt : ∀ t < m, ∀ p, p.Prime → i < p → ¬ p ∣ a + 2 * t := fun t ht p hp hpi =>
    c48_odd_Ioc_not_dvd_gt n i j (a + 2 * t) p (by omega) hij hn hno (hmem t ht) (hodd t ht) hp hpi
  have hge_x : ∀ t < m, i + 3 ≤ a + 2 * t := by
    intro t ht; dsimp only [a]; split_ifs <;> omega
  have hnot2 : ∀ t < m, ¬ 2 ∣ a + 2 * t := by
    intro t ht h2; obtain ⟨k, hk⟩ := hodd t ht; omega
  by_cases hi7 : i ≤ 7
  · have hsumD : ∑ d ∈ ({3, 5} : Finset ℕ), ((m - 1) / d + 1) < m := by
      have hm : m = 3 := by omega
      rw [hm]
      decide
    obtain ⟨t, ht, hnd⟩ := c51_exists_odd_ap_not_dvd_finset a m ({3, 5} : Finset ℕ)
      (by decide) hsumD
    set x := a + 2 * t
    have hx_ge : 9 ≤ x := by have := hge_x t ht; omega
    have hpf : ∀ p, p.Prime → p ∣ x → p ∈ ({7} : Finset ℕ) := by
      intro p hp hpx
      have hp2 : p ≠ 2 := by rintro rfl; exact hnot2 t ht hpx
      have hple : p ≤ 7 := by by_contra h; exact hgt t ht p hp (by omega) hpx
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      interval_cases p
      · exact absurd hpx (hnd 3 (by decide))
      · exact absurd hp (by decide)
      · exact absurd hpx (hnd 5 (by decide))
      · exact absurd hp (by decide)
      · exact Finset.mem_singleton_self 7
    have hexp : ∀ p ∈ ({7} : Finset ℕ), p.Prime → ¬ p ^ (1 + 1) ∣ x := by
      intro p hp _
      rw [Finset.mem_singleton.mp hp]
      by_cases h7 : i = 7
      · have h := c48_odd_Ioc_not_sq_dvd_self n i j x (by omega) hij hn hno
          (hmem t ht) (hodd t ht) (by rw [h7]; decide)
        simpa [h7] using h
      · intro h49
        have h7d : 7 ∣ x := dvd_trans (by decide) h49
        exact hgt t ht 7 (by decide) (by omega) h7d
    have hpr : ∏ p ∈ ({7} : Finset ℕ), p ^ 1 = 7 := by decide
    exact c51_odd_ap_not_smooth_of_bound x (by omega) {7} (fun _ => 1) (by decide) hpf hexp (by omega)
  · by_cases hi12 : i ≤ 12
    · set D : Finset ℕ := if i ≤ 10 then {9, 5, 7} else {9, 5, 7, 11}
      have hoddD : ∀ d ∈ D, 1 ≤ d ∧ d % 2 = 1 := by
        dsimp only [D]; split_ifs <;> decide
      have hsumD : ∑ d ∈ D, ((m - 1) / d + 1) < m := by
        dsimp only [D]; split_ifs
        · have hm : m = 4 ∨ m = 5 := by omega
          rcases hm with hm | hm <;> rw [hm] <;> decide
        · have hm : m = 5 ∨ m = 6 := by omega
          rcases hm with hm | hm <;> rw [hm] <;> decide
      obtain ⟨t, ht, hnd⟩ := c51_exists_odd_ap_not_dvd_finset a m D hoddD hsumD
      set x := a + 2 * t
      have hx_ge : 11 ≤ x := by have := hge_x t ht; omega
      have hpf : ∀ p, p.Prime → p ∣ x → p ∈ ({3} : Finset ℕ) := by
        intro p hp hpx
        have hp2 : p ≠ 2 := by rintro rfl; exact hnot2 t ht hpx
        have hple : p ≤ 12 := by by_contra h; exact hgt t ht p hp (by omega) hpx
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hnd5 : ¬ 5 ∣ x := hnd 5 (by dsimp only [D]; split_ifs <;> decide)
        have hnd7 : ¬ 7 ∣ x := hnd 7 (by dsimp only [D]; split_ifs <;> decide)
        interval_cases p
        · exact Finset.mem_singleton_self 3
        · exact absurd hp (by decide)
        · exact absurd hpx hnd5
        · exact absurd hp (by decide)
        · exact absurd hpx hnd7
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · by_cases hi10 : i ≤ 10
          · exact absurd hpx (hgt t ht 11 (by decide) (by omega))
          · exact absurd hpx (hnd 11 (by dsimp only [D]; simp [hi10]))
        · exact absurd hp (by decide)
      have hexp : ∀ p ∈ ({3} : Finset ℕ), p.Prime → ¬ p ^ (1 + 1) ∣ x := by
        intro p hp _
        rw [Finset.mem_singleton.mp hp]
        exact hnd 9 (by dsimp only [D]; split_ifs <;> decide)
      have hpr : ∏ p ∈ ({3} : Finset ℕ), p ^ 1 = 3 := by decide
      exact c51_odd_ap_not_smooth_of_bound x (by omega) {3} (fun _ => 1) (by decide) hpf hexp (by omega)
    · set D : Finset ℕ := {9, 25, 7, 11, 13}
      have hsumD : ∑ d ∈ D, ((m - 1) / d + 1) < m := by
        have hm : m = 6 ∨ m = 7 ∨ m = 8 := by omega
        rcases hm with hm | hm | hm <;> rw [hm] <;> decide
      obtain ⟨t, ht, hnd⟩ := c51_exists_odd_ap_not_dvd_finset a m D (by decide) hsumD
      set x := a + 2 * t
      have hx_ge : 16 ≤ x := by have := hge_x t ht; omega
      have hpf : ∀ p, p.Prime → p ∣ x → p ∈ ({3, 5} : Finset ℕ) := by
        intro p hp hpx
        have hp2 : p ≠ 2 := by rintro rfl; exact hnot2 t ht hpx
        have hple : p ≤ 16 := by by_contra h; exact hgt t ht p hp (by omega) hpx
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        interval_cases p
        · exact Finset.mem_insert_self 3 {5}
        · exact absurd hp (by decide)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 5)
        · exact absurd hp (by decide)
        · exact absurd hpx (hnd 7 (by decide))
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hpx (hnd 11 (by decide))
        · exact absurd hp (by decide)
        · exact absurd hpx (hnd 13 (by decide))
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      have hexp : ∀ p ∈ ({3, 5} : Finset ℕ), p.Prime → ¬ p ^ (1 + 1) ∣ x := by
        intro p hp _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hnd 9 (by decide)
        · exact hnd 25 (by decide)
      have hpr : ∏ p ∈ ({3, 5} : Finset ℕ), p ^ 1 = 15 := by decide
      exact c51_odd_ap_not_smooth_of_bound x (by omega) {3, 5} (fun _ => 1) (by decide) hpf hexp (by omega)

private lemma c53_central_i17_30_of_Q (n i j : ℕ) (hi : 17 ≤ i) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1)
    (Q : Finset ℕ) (hQodd : ∀ d ∈ Q, 1 ≤ d ∧ d % 2 = 1)
    (hQsum : ∑ d ∈ Q, ((i / 2 - 1) / d + 1) < i / 2)
    (h9 : 9 ∈ Q) (h25 : 25 ∈ Q)
    (hQp : ∀ p, p.Prime → 7 ≤ p → p ≤ i → p ∈ Q) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno
  push Not at hno
  set m := i / 2
  set a := if (n - i + 1) % 2 = 1 then n - i + 1 else n - i + 2
  have ha_odd : a % 2 = 1 := by
    dsimp [a]
    split_ifs with h <;> omega
  have ha_lo : n - i < a := by
    dsimp [a]
    split_ifs <;> omega
  have hbound : ∀ t < m, a + 2 * t ≤ n := by
    intro t ht
    dsimp [a, m] at *
    split_ifs <;> omega
  obtain ⟨t, ht, hnotdvd⟩ := c51_exists_odd_ap_not_dvd_finset a m Q hQodd hQsum
  set x := a + 2 * t
  have hx_mem : x ∈ Finset.Ioc (n - i) n :=
    Finset.mem_Ioc.mpr ⟨by omega, hbound t ht⟩
  have hx_odd : Odd x := by
    rw [Nat.odd_iff]
    omega
  have hx0 : x ≠ 0 := by omega
  have hpf : ∀ p, p.Prime → p ∣ x → p ∈ ({3, 5} : Finset ℕ) := by
    intro p hp hdvd
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      have := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have hple : p ≤ i := by
      by_contra hgt
      exact c48_odd_Ioc_not_dvd_gt n i j x p (by omega) hij hn hno hx_mem hx_odd hp (by omega) hdvd
    by_cases hp7 : 7 ≤ p
    · exact False.elim (hnotdvd p (hQp p hp hp7 hple) hdvd)
    · have hp35 : p = 3 ∨ p = 5 := by
        have := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
        have h6 : p ≠ 6 := fun h => by subst h; norm_num at hp
        omega
      rcases hp35 with rfl | rfl <;> simp
  have hexp : ∀ p ∈ ({3, 5} : Finset ℕ), p.Prime → ¬ p ^ ((fun _ => 1) p + 1) ∣ x := by
    intro p hp _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hnotdvd 9 h9
    · exact hnotdvd 25 h25
  have hprod : ∏ p ∈ ({3, 5} : Finset ℕ), p ^ ((fun _ => 1) p) < x := by
    have : ∏ p ∈ ({3, 5} : Finset ℕ), p ^ ((fun _ => 1) p) = 15 := by decide
    rw [this]
    omega
  exact c51_odd_ap_not_smooth_of_bound x hx0 {3, 5} (fun _ => 1)
    (by decide) hpf hexp hprod

private lemma c53_prime_ge7_le30 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hp30 : p ≤ 30) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
  have hnd2 : p % 2 ≠ 0 := fun h => by
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  have hnd3 : p % 3 ≠ 0 := fun h => by
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h1 <;> omega
  have hnd5 : p % 5 ≠ 0 := fun h => by
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h1 <;> omega
  have hcheck : ∀ k : Fin 31, 7 ≤ k.val → k.val % 2 ≠ 0 → k.val % 3 ≠ 0 → k.val % 5 ≠ 0 →
      k.val = 7 ∨ k.val = 11 ∨ k.val = 13 ∨ k.val = 17 ∨ k.val = 19 ∨ k.val = 23 ∨ k.val = 29 := by
    decide
  exact hcheck ⟨p, by omega⟩ hp7 hnd2 hnd3 hnd5

private lemma c53_central_i17_30 (n i j : ℕ) (hi1 : 17 ≤ i) (hi2 : i ≤ 30) (hij : i < j)
    (hn : n = 2 * j ∨ n = 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_cases h18 : i ≤ 18
  · have hm : i / 2 = 8 ∨ i / 2 = 9 := by omega
    refine c53_central_i17_30_of_Q n i j hi1 hij hn {9, 25, 7, 11, 13, 17}
      (by decide) ?_ (by decide) (by decide) ?_
    · rcases hm with h | h <;> rw [h] <;> decide
    · intro p hp hp7 hpi
      rcases c53_prime_ge7_le30 p hp hp7 (by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega
  · by_cases h22 : i ≤ 22
    · have hm : i / 2 = 9 ∨ i / 2 = 10 ∨ i / 2 = 11 := by omega
      refine c53_central_i17_30_of_Q n i j hi1 hij hn {9, 25, 7, 11, 13, 17, 19}
        (by decide) ?_ (by decide) (by decide) ?_
      · rcases hm with h | h | h <;> rw [h] <;> decide
      · intro p hp hp7 hpi
        rcases c53_prime_ge7_le30 p hp hp7 (by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega
    · by_cases h28 : i ≤ 28
      · have hm : i / 2 = 11 ∨ i / 2 = 12 ∨ i / 2 = 13 ∨ i / 2 = 14 := by omega
        refine c53_central_i17_30_of_Q n i j hi1 hij hn {9, 25, 7, 11, 13, 17, 19, 23}
          (by decide) ?_ (by decide) (by decide) ?_
        · rcases hm with h | h | h | h <;> rw [h] <;> decide
        · intro p hp hp7 hpi
          rcases c53_prime_ge7_le30 p hp hp7 (by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega
      · have hm : i / 2 = 14 ∨ i / 2 = 15 := by omega
        refine c53_central_i17_30_of_Q n i j hi1 hij hn {9, 25, 7, 11, 13, 17, 19, 23, 29}
          (by decide) ?_ (by decide) (by decide) ?_
        · rcases hm with h | h <;> rw [h] <;> decide
        · intro p hp hp7 hpi
          rcases c53_prime_ge7_le30 p hp hp7 (by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma c56_two_pow_mul_fac_dvd_double_fac (q : ℕ) :
    2 ^ q * q.factorial ∣ (2 * q).factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : (2 * (q + 1)).factorial = (2 * (q + 1)) * ((2 * q + 1) * (2 * q).factorial) := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h1, pow_succ, Nat.factorial_succ]
    have h2 : 2 ^ q * 2 * ((q + 1) * q.factorial) = 2 * (q + 1) * (2 ^ q * q.factorial) := by ring
    rw [h2]
    exact mul_dvd_mul_left (2 * (q + 1)) (dvd_mul_of_dvd_right ih (2 * q + 1))

private lemma c56_exists_two_pow_dvd_fac (k : ℕ) :
    ∃ a : ℕ, 2 ^ a ∣ k.factorial ∧ 2 ^ k ≤ (k + 1) * 2 ^ a := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k'
    · exact ⟨0, by simp, by simp⟩
    · set q := (k' + 1) / 2
      have hq_lt : q < k' + 1 := Nat.div_lt_self (Nat.succ_pos _) (by norm_num)
      obtain ⟨aq, haq_dvd, haq_le⟩ := ih q hq_lt
      refine ⟨q + aq, ?_, ?_⟩
      · have h1 : 2 ^ q * q.factorial ∣ (2 * q).factorial := c56_two_pow_mul_fac_dvd_double_fac q
        have h2 : 2 ^ (q + aq) ∣ (2 * q).factorial := by
          rw [pow_add]
          exact dvd_trans (mul_dvd_mul_left (2 ^ q) haq_dvd) h1
        exact dvd_trans h2 (Nat.factorial_dvd_factorial (by omega))
      · rcases Nat.even_or_odd (k' + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hqr : q = r := by omega
          rw [hqr, hr, show r + r = 2 * r by omega, pow_add, pow_mul]
          calc (2 ^ 2) ^ r = 2 ^ r * 2 ^ r := by rw [← pow_add, ← pow_mul]; ring
            _ ≤ 2 ^ r * ((r + 1) * 2 ^ aq) := Nat.mul_le_mul_left _ (hqr ▸ haq_le)
            _ = (r + 1) * (2 ^ r * 2 ^ aq) := by ring
            _ ≤ (2 * r + 1) * (2 ^ r * 2 ^ aq) := Nat.mul_le_mul_right _ (by omega)
        · have hqr : q = r := by omega
          rw [hqr, hr, pow_succ, pow_mul, pow_add]
          calc (2 ^ 2) ^ r * 2 = 2 * (2 ^ r * 2 ^ r) := by rw [← pow_add, ← pow_mul]; ring
            _ ≤ 2 * (2 ^ r * ((r + 1) * 2 ^ aq)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hqr ▸ haq_le))
            _ = (2 * r + 1 + 1) * (2 ^ r * 2 ^ aq) := by ring

private lemma c56_fac_mul_prod_add (m k : ℕ) :
    m.factorial * ∏ t ∈ Finset.range k, (m + 1 + t) = (m + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show m + (k + 1) = (m + k) + 1 by omega,
        Nat.factorial_succ]
    ring

private lemma c56_fac_mul_prod_even_eq (m : ℕ) :
    m.factorial * ∏ t ∈ Finset.range m, (2 * m + 2 + 2 * t) = 2 ^ m * (2 * m).factorial := by
  have h1 : ∏ t ∈ Finset.range m, (2 * m + 2 + 2 * t) =
      ∏ t ∈ Finset.range m, (2 * (m + 1 + t)) := by
    refine Finset.prod_congr rfl fun t _ => ?_; omega
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h2 := c56_fac_mul_prod_add m m
  rw [show m + m = 2 * m by omega] at h2
  calc m.factorial * (2 ^ m * ∏ t ∈ Finset.range m, (m + 1 + t))
      = 2 ^ m * (m.factorial * ∏ t ∈ Finset.range m, (m + 1 + t)) := by ring
    _ = 2 ^ m * (2 * m).factorial := by rw [h2]

private lemma c56_four_pow_le_mul_central_choose (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k = 4 ^ m := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [← hsum]
  calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
      ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun k _ => ?_
        have := Nat.choose_le_middle k (2 * m)
        simpa [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)] using this
    _ = (2 * m + 1) * (2 * m).choose m := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma c56_two_pow_mul_odd_dvd_fac_le (k x : ℕ) (hdvd : x ∣ k.factorial) (hodd : x % 2 = 1) :
    2 ^ k * x ≤ (k + 1).factorial := by
  obtain ⟨a, ha_dvd, ha_le⟩ := c56_exists_two_pow_dvd_fac k
  have hcop : Nat.Coprime (2 ^ a) x := by
    refine Nat.Coprime.pow_left a ?_
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have hmul_dvd : 2 ^ a * x ∣ k.factorial := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hdvd
  have hmul_le : 2 ^ a * x ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hmul_dvd
  calc 2 ^ k * x ≤ ((k + 1) * 2 ^ a) * x := Nat.mul_le_mul_right x ha_le
    _ = (k + 1) * (2 ^ a * x) := by ring
    _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_left (k + 1) hmul_le
    _ = (k + 1).factorial := (Nat.factorial_succ k).symm

private lemma c56_prod_even_le_mul_pow (m S : ℕ) (hSm : S ≤ m) :
    ∏ t ∈ Finset.range m, (2 * m + 2 + 2 * t) ≤
      (∏ t ∈ Finset.range (m - S), (2 * m + 2 + 2 * t)) * (4 * m) ^ S := by
  have hsplit : ∏ t ∈ Finset.range m, (2 * m + 2 + 2 * t) =
      (∏ t ∈ Finset.range (m - S), (2 * m + 2 + 2 * t)) *
        (∏ t ∈ Finset.range S, (2 * m + 2 + 2 * (m - S + t))) := by
    rw [← Finset.prod_range_add, Nat.sub_add_cancel hSm]
  rw [hsplit]
  refine Nat.mul_le_mul_left _ ?_
  calc ∏ t ∈ Finset.range S, (2 * m + 2 + 2 * (m - S + t))
      ≤ ∏ _t ∈ Finset.range S, (4 * m) := by
        refine Finset.prod_le_prod fun t ht => ?_
        have ht' : t < S := Finset.mem_range.mp ht
        omega
    _ = (4 * m) ^ S := by rw [Finset.prod_const, Finset.card_range]

private lemma c56_four_pow_choose_of_rising (m S x : ℕ) (hm : 1 ≤ m) (hSm : S ≤ m)
    (hdvd : x ∣ (m - 1).factorial) (hodd : x % 2 = 1)
    (hrise : ∏ t ∈ Finset.range (m - S), (2 * m + 2 + 2 * t) ≤ x) :
    4 ^ m * (2 * m).choose m ≤ 2 * (4 * m) ^ S := by
  have hfac_eq := c56_fac_mul_prod_even_eq m
  have hprod_le := c56_prod_even_le_mul_pow m S hSm
  have hodd_le := c56_two_pow_mul_odd_dvd_fac_le (m - 1) x hdvd hodd
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  rw [hm1] at hodd_le
  have hstep1 : 2 ^ m * (2 * m).factorial ≤ m.factorial * x * (4 * m) ^ S := by
    rw [← hfac_eq]
    calc m.factorial * ∏ t ∈ Finset.range m, (2 * m + 2 + 2 * t)
        ≤ m.factorial * ((∏ t ∈ Finset.range (m - S), (2 * m + 2 + 2 * t)) * (4 * m) ^ S) :=
          Nat.mul_le_mul_left _ hprod_le
      _ = m.factorial * (∏ t ∈ Finset.range (m - S), (2 * m + 2 + 2 * t)) * (4 * m) ^ S := by ring
      _ ≤ m.factorial * x * (4 * m) ^ S :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrise)
  have h2m : 2 * (2 ^ (m - 1) * 2 ^ m) = 4 ^ m := by
    rw [← pow_add, ← pow_succ', show (m - 1) + m + 1 = 2 * m by omega, pow_mul]
    norm_num
  have hstep2 : 4 ^ m * (2 * m).factorial ≤ 2 * (m.factorial * m.factorial) * (4 * m) ^ S := by
    calc 4 ^ m * (2 * m).factorial
        = 2 * (2 ^ (m - 1) * (2 ^ m * (2 * m).factorial)) := by
          rw [← h2m]; ring
      _ ≤ 2 * (2 ^ (m - 1) * (m.factorial * x * (4 * m) ^ S)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hstep1)
      _ = 2 * (m.factorial * (2 ^ (m - 1) * x)) * (4 * m) ^ S := by ring
      _ ≤ 2 * (m.factorial * m.factorial) * (4 * m) ^ S :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hodd_le))
  have hchoose : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [show 2 * m - m = m by omega] using this
  have hmul : (4 ^ m * (2 * m).choose m) * (m.factorial * m.factorial) ≤
      (2 * (4 * m) ^ S) * (m.factorial * m.factorial) := by
    calc (4 ^ m * (2 * m).choose m) * (m.factorial * m.factorial)
        = 4 ^ m * ((2 * m).choose m * m.factorial * m.factorial) := by ring
      _ = 4 ^ m * (2 * m).factorial := by rw [hchoose]
      _ ≤ 2 * (m.factorial * m.factorial) * (4 * m) ^ S := hstep2
      _ = (2 * (4 * m) ^ S) * (m.factorial * m.factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m))

private lemma c56_sixteen_pow_of_rising (m S x : ℕ) (hm : 1 ≤ m) (hSm : S ≤ m)
    (hdvd : x ∣ (m - 1).factorial) (hodd : x % 2 = 1)
    (hrise : ∏ t ∈ Finset.range (m - S), (2 * m + 2 + 2 * t) ≤ x) :
    16 ^ m ≤ 2 * (2 * m + 1) * (4 * m) ^ S := by
  have h4 := c56_four_pow_choose_of_rising m S x hm hSm hdvd hodd hrise
  have hmid := c56_four_pow_le_mul_central_choose m
  calc 16 ^ m = 4 ^ m * 4 ^ m := by
        rw [show (16 : ℕ) = 4 * 4 by norm_num, mul_pow]
    _ ≤ 4 ^ m * ((2 * m + 1) * (2 * m).choose m) := Nat.mul_le_mul_left _ hmid
    _ = (2 * m + 1) * (4 ^ m * (2 * m).choose m) := by ring
    _ ≤ (2 * m + 1) * (2 * (4 * m) ^ S) := Nat.mul_le_mul_left _ h4
    _ = 2 * (2 * m + 1) * (4 * m) ^ S := by ring

private lemma c56_prod_range_le_prod_finset (a : ℕ) (R : Finset ℕ) :
    ∏ t ∈ Finset.range R.card, (a + 2 * t) ≤ ∏ t ∈ R, (a + 2 * t) := by
  induction h : R.card generalizing R with
  | zero =>
    have hR : R = ∅ := Finset.card_eq_zero.mp h
    simp [hR]
  | succ n ih =>
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    set M := R.max' hne
    have hM_mem : M ∈ R := Finset.max'_mem R hne
    have hsub : R ⊆ Finset.range (M + 1) := by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' R x hx))
    have hn_le_M : n ≤ M := by
      have hc := Finset.card_le_card hsub
      rw [h, Finset.card_range] at hc
      omega
    set R' := R.erase M
    have hR'_card : R'.card = n := by
      rw [Finset.card_erase_of_mem hM_mem, h]; omega
    have hih := ih R' hR'_card
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase R (fun t => a + 2 * t) hM_mem, mul_comm]
    exact Nat.mul_le_mul (by omega) hih

private lemma c56_prod_range_mono (a r₁ r₂ : ℕ) (ha : 1 ≤ a) (hr : r₁ ≤ r₂) :
    ∏ t ∈ Finset.range r₁, (a + 2 * t) ≤ ∏ t ∈ Finset.range r₂, (a + 2 * t) := by
  have hsplit : ∏ t ∈ Finset.range r₂, (a + 2 * t) =
      (∏ t ∈ Finset.range r₁, (a + 2 * t)) *
        ∏ t ∈ Finset.range (r₂ - r₁), (a + 2 * (r₁ + t)) := by
    rw [← Finset.prod_range_add, Nat.add_sub_of_le hr]
  rw [hsplit]
  have hpos : 1 ≤ ∏ t ∈ Finset.range (r₂ - r₁), (a + 2 * (r₁ + t)) :=
    Finset.one_le_prod fun t _ => by omega
  calc ∏ t ∈ Finset.range r₁, (a + 2 * t)
      = (∏ t ∈ Finset.range r₁, (a + 2 * t)) * 1 := (mul_one _).symm
    _ ≤ (∏ t ∈ Finset.range r₁, (a + 2 * t)) *
          ∏ t ∈ Finset.range (r₂ - r₁), (a + 2 * (r₁ + t)) := Nat.mul_le_mul_left _ hpos

private lemma c56_fac_factorization_eq_sum (k p : ℕ) :
    k.factorial.factorization p = ∑ d ∈ Finset.Icc 1 k, d.factorization p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]

private lemma c56_odd_ap_val_le_sub_left (a p t k : ℕ) (hp : p.Prime) (hp2 : p % 2 = 1)
    (htk : t < k) (hle : (a + 2 * t).factorization p ≤ (a + 2 * k).factorization p) :
    (a + 2 * t).factorization p ≤ (k - t).factorization p := by
  set e := (a + 2 * t).factorization p
  have hdt : p ^ e ∣ a + 2 * t := Nat.ordProj_dvd (a + 2 * t) p
  have hdk : p ^ e ∣ a + 2 * k :=
    dvd_trans (Nat.pow_dvd_pow p hle) (Nat.ordProj_dvd (a + 2 * k) p)
  have hp_not_dvd_2 : ¬ p ∣ 2 := by
    intro h
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
    have hge2 : 2 ≤ p := hp.two_le
    omega
  have hcop : Nat.Coprime (p ^ e) 2 :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hp_not_dvd_2)
  have hdiff : p ^ e ∣ 2 * (k - t) := by
    have heq : (a + 2 * k) - (a + 2 * t) = 2 * (k - t) := by omega
    rw [← heq]
    exact Nat.dvd_sub hdk hdt
  have hd : p ^ e ∣ k - t := hcop.dvd_of_dvd_mul_left hdiff
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hd

private lemma c56_odd_ap_val_le_sub_right (a p t k : ℕ) (hp : p.Prime) (hp2 : p % 2 = 1)
    (hkt : k < t) (hle : (a + 2 * t).factorization p ≤ (a + 2 * k).factorization p) :
    (a + 2 * t).factorization p ≤ (t - k).factorization p := by
  set e := (a + 2 * t).factorization p
  have hdt : p ^ e ∣ a + 2 * t := Nat.ordProj_dvd (a + 2 * t) p
  have hdk : p ^ e ∣ a + 2 * k :=
    dvd_trans (Nat.pow_dvd_pow p hle) (Nat.ordProj_dvd (a + 2 * k) p)
  have hp_not_dvd_2 : ¬ p ∣ 2 := by
    intro h
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
    have hge2 : 2 ≤ p := hp.two_le
    omega
  have hcop : Nat.Coprime (p ^ e) 2 :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hp_not_dvd_2)
  have hdiff : p ^ e ∣ 2 * (t - k) := by
    have heq : (a + 2 * t) - (a + 2 * k) = 2 * (t - k) := by omega
    rw [← heq]
    exact Nat.dvd_sub hdt hdk
  have hd : p ^ e ∣ t - k := hcop.dvd_of_dvd_mul_left hdiff
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hd

private lemma c56_prod_odd_mod_two (R : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ t ∈ R, f t % 2 = 1) :
    (∏ t ∈ R, f t) % 2 = 1 := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert t s hts ih =>
    rw [Finset.prod_insert hts]
    have ht : f t % 2 = 1 := hf t (Finset.mem_insert_self t s)
    have hs : (∏ x ∈ s, f x) % 2 = 1 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Nat.mul_mod, ht, hs]

private lemma c56_odd_ap_deletion_exists (a m S : ℕ) (hm : 1 ≤ m) (ha : a % 2 = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 2 = 1) (hPS : P.card ≤ S) (hSm : S ≤ m)
    (hpf : ∀ t < m, ∀ p, p.Prime → p ∣ a + 2 * t → p ∈ P) :
    ∃ x : ℕ, x ∣ (m - 1).factorial ∧ x % 2 = 1 ∧
      ∏ t ∈ Finset.range (m - S), (a + 2 * t) ≤ x := by
  classical
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let kmax : ℕ → ℕ := fun p =>
    Classical.choose (Finset.exists_max_image (Finset.range m)
      (fun t => (a + 2 * t).factorization p) hne)
  have hkmax_spec : ∀ p, kmax p ∈ Finset.range m ∧
      ∀ t ∈ Finset.range m, (a + 2 * t).factorization p ≤ (a + 2 * kmax p).factorization p :=
    fun p => Classical.choose_spec (Finset.exists_max_image (Finset.range m)
      (fun t => (a + 2 * t).factorization p) hne)
  set D := P.image kmax
  set R := (Finset.range m) \ D
  set x := ∏ t ∈ R, (a + 2 * t)
  have hx_ne : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => by omega
  have hcard : m - S ≤ R.card := by
    have hD : D.card ≤ S := le_trans Finset.card_image_le hPS
    have hsub : m - D.card ≤ R.card := by
      have := Finset.le_card_sdiff D (Finset.range m)
      simpa [R, Finset.card_range] using this
    omega
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [← Nat.factorization_le_iff_dvd hx_ne (Nat.factorial_ne_zero (m - 1))]
    intro p
    by_cases hp : p.Prime
    · have hxfac : x.factorization p = ∑ t ∈ R, (a + 2 * t).factorization p := by
        have := Nat.factorization_prod (S := R) (g := fun t => a + 2 * t)
          (fun t _ => by omega)
        simpa [x] using congrArg (fun f => f p) this
      rw [hxfac]
      by_cases hpP : p ∈ P
      · have hp2 : p % 2 = 1 := (hP p hpP).2
        set k := kmax p
        have hk_lt : k < m := Finset.mem_range.mp (hkmax_spec p).1
        have hk_notR : k ∉ R := by
          intro hmem
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem kmax hpP)
        set Rlo := R.filter (fun t => t < k)
        set Rhi := R.filter (fun t => k < t)
        have hdisj : Disjoint Rlo Rhi := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          have h1 := (Finset.mem_filter.mp ht1).2
          have h2 := (Finset.mem_filter.mp ht2).2
          omega
        have hunion : R = Rlo ∪ Rhi := by
          ext t
          simp only [Rlo, Rhi, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro ht
            have hne_tk : t ≠ k := fun h => hk_notR (h ▸ ht)
            rcases lt_or_gt_of_ne hne_tk with hlt | hgt
            · exact Or.inl ⟨ht, hlt⟩
            · exact Or.inr ⟨ht, hgt⟩
          · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
        rw [hunion, Finset.sum_union hdisj]
        have hlo : ∑ t ∈ Rlo, (a + 2 * t).factorization p ≤ k.factorial.factorization p := by
          calc ∑ t ∈ Rlo, (a + 2 * t).factorization p
              ≤ ∑ t ∈ Rlo, (k - t).factorization p := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htR := (Finset.mem_filter.mp ht).1
                have htk := (Finset.mem_filter.mp ht).2
                have htm := (Finset.mem_sdiff.mp htR).1
                exact c56_odd_ap_val_le_sub_left a p t k hp hp2 htk ((hkmax_spec p).2 t htm)
            _ = ∑ d ∈ Rlo.image (fun t => k - t), d.factorization p := by
                symm
                refine Finset.sum_image fun t1 ht1 t2 ht2 heq => ?_
                have h1 := (Finset.mem_filter.mp ht1).2
                have h2 := (Finset.mem_filter.mp ht2).2
                omega
            _ ≤ ∑ d ∈ Finset.Icc 1 k, d.factorization p := by
                refine Finset.sum_le_sum_of_subset ?_
                intro d hd
                rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
                have htk := (Finset.mem_filter.mp ht).2
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            _ = k.factorial.factorization p := (c56_fac_factorization_eq_sum k p).symm
        have hhi : ∑ t ∈ Rhi, (a + 2 * t).factorization p ≤
            (m - 1 - k).factorial.factorization p := by
          calc ∑ t ∈ Rhi, (a + 2 * t).factorization p
              ≤ ∑ t ∈ Rhi, (t - k).factorization p := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htR := (Finset.mem_filter.mp ht).1
                have hkt := (Finset.mem_filter.mp ht).2
                have htm := (Finset.mem_sdiff.mp htR).1
                exact c56_odd_ap_val_le_sub_right a p t k hp hp2 hkt ((hkmax_spec p).2 t htm)
            _ = ∑ d ∈ Rhi.image (fun t => t - k), d.factorization p := by
                symm
                refine Finset.sum_image fun t1 ht1 t2 ht2 heq => ?_
                have h1 := (Finset.mem_filter.mp ht1).2
                have h2 := (Finset.mem_filter.mp ht2).2
                omega
            _ ≤ ∑ d ∈ Finset.Icc 1 (m - 1 - k), d.factorization p := by
                refine Finset.sum_le_sum_of_subset ?_
                intro d hd
                rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
                have htR := (Finset.mem_filter.mp ht).1
                have hkt := (Finset.mem_filter.mp ht).2
                have htm : t < m := Finset.mem_range.mp (Finset.mem_sdiff.mp htR).1
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            _ = (m - 1 - k).factorial.factorization p :=
                (c56_fac_factorization_eq_sum (m - 1 - k) p).symm
        have hfac_dvd : k.factorial * (m - 1 - k).factorial ∣ (m - 1).factorial := by
          have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ m - 1 by omega)
          exact ⟨(m - 1).choose k, by linarith⟩
        have hfac_le : k.factorial.factorization p + (m - 1 - k).factorial.factorization p ≤
            (m - 1).factorial.factorization p := by
          have hle := (Nat.factorization_le_iff_dvd
            (mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (m - 1 - k)))
            (Nat.factorial_ne_zero (m - 1))).mpr hfac_dvd p
          rw [Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (m - 1 - k))] at hle
          simpa using hle
        exact le_trans (add_le_add hlo hhi) hfac_le
      · have hzero : ∑ t ∈ R, (a + 2 * t).factorization p = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have htm : t < m := Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1
          have hndvd : ¬ p ∣ a + 2 * t := fun hd => hpP (hpf t htm p hp hd)
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hzero]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · exact c56_prod_odd_mod_two R (fun t => a + 2 * t) (fun t _ => by omega)
  · exact le_trans (c56_prod_range_mono a (m - S) R.card (by omega) hcard)
      (c56_prod_range_le_prod_finset a R)

private lemma c56_central_odd_Ioc_prime_le (n i j a p : ℕ) (_hi : 3 ≤ i) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1)
    (hno : ∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j))
    (ha_lo : n - i < a) (ha_hi : a ≤ n) (ha_odd : a % 2 = 1)
    (hp : p.Prime) (hpa : p ∣ a) :
    p ≤ i ∧ p % 2 = 1 := by
  have hp2 : p % 2 = 1 := by
    rcases hpa with ⟨q, hq⟩
    have hmod : (p * q) % 2 = 1 := hq ▸ ha_odd
    rw [Nat.mul_mod] at hmod
    rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
    · rw [hp0] at hmod; simp at hmod
    · exact hp1
  refine ⟨?_, hp2⟩
  by_contra hlt
  push Not at hlt
  have hpi : p ∣ n.choose i :=
    c40_prime_dvd_choose_of_dvd_mem_Ioc n i a p (by omega) hp hlt
      (Finset.mem_Ioc.mpr ⟨ha_lo, ha_hi⟩) hpa
  rcases hpa with ⟨q, hq⟩
  have hq_odd : q % 2 = 1 := by
    have hmod : (p * q) % 2 = 1 := hq ▸ ha_odd
    rw [Nat.mul_mod] at hmod
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · rw [hq0] at hmod; simp at hmod
    · exact hq1
  set r := q / 2
  have hqr : q = 2 * r + 1 := by omega
  have hn_lt : n + 1 < p * (q + 1) := by
    have : p * (q + 1) = a + p := by rw [hq]; ring
    omega
  have hn_div : q ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by rw [mul_comm]; omega)
  have h1 : j < p * (r + 1) := by
    have : p * (q + 1) = 2 * (p * (r + 1)) := by rw [hqr]; ring
    omega
  have h2 : n - j < p * (r + 1) := by
    have : p * (q + 1) = 2 * (p * (r + 1)) := by rw [hqr]; ring
    omega
  have hj_div : j / p < r + 1 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by rw [mul_comm]; exact h1)
  have hnj_div : (n - j) / p < r + 1 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by rw [mul_comm]; exact h2)
  have hdiv_lt : j / p ^ 1 + (n - j) / p ^ 1 < n / p ^ 1 := by
    simp only [pow_one]
    omega
  have hpj : p ∣ n.choose j :=
    c48_prime_dvd_choose_of_div_add_lt n j p 1 hp (le_refl 1) (by omega) hdiv_lt
  exact hno p hp (by omega) (Nat.dvd_gcd hpi hpj)

private lemma c56_central_deletion_exists (n i j S : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1)
    (hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j))
    (hS : ((Finset.Icc 3 i).filter (fun p => p.Prime ∧ p % 2 = 1)).card ≤ S)
    (hSm : S ≤ i / 2) :
    ∃ x : ℕ, x ∣ (i / 2 - 1).factorial ∧ x % 2 = 1 ∧
      ∏ t ∈ Finset.range (i / 2 - S), (i + 3 + i % 2 + 2 * t) ≤ x := by
  set a := if (n - i + 1) % 2 = 1 then n - i + 1 else n - i + 2
  have ha_odd : a % 2 = 1 := by simp only [a]; split_ifs <;> omega
  have ha_ge : i + 3 + i % 2 ≤ a := by simp only [a]; split_ifs <;> omega
  set P := (Finset.Icc 3 i).filter (fun p => p.Prime ∧ p % 2 = 1)
  have hP : ∀ p ∈ P, p.Prime ∧ p % 2 = 1 := fun p hp => (Finset.mem_filter.mp hp).2
  have hpf : ∀ t < i / 2, ∀ p, p.Prime → p ∣ a + 2 * t → p ∈ P := by
    intro t ht p hp hpdvd
    have ha_lo : n - i < a + 2 * t := by simp only [a]; split_ifs <;> omega
    have ha_hi : a + 2 * t ≤ n := by simp only [a]; split_ifs <;> omega
    have hres := c56_central_odd_Ioc_prime_le n i j (a + 2 * t) p hi hij hn_lo hn_hi hno
      ha_lo ha_hi (by omega) hp hpdvd
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hres.1⟩, hp, hres.2⟩
  obtain ⟨x, hdvd, hodd, hprod⟩ := c56_odd_ap_deletion_exists a (i / 2) S (by omega) ha_odd
    P hP hS hSm hpf
  refine ⟨x, hdvd, hodd, le_trans ?_ hprod⟩
  exact Finset.prod_le_prod fun t _ => by omega

private lemma c56_central_pow_16_bound (n i j S : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1)
    (hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j))
    (hS : ((Finset.Icc 3 i).filter (fun p => p.Prime ∧ p % 2 = 1)).card ≤ S)
    (hSm : S ≤ i / 2) :
    16 ^ (i / 2) ≤ 2 * (2 * (i / 2) + 1) * (4 * (i / 2)) ^ S := by
  obtain ⟨x, hdvd, hodd, hprod⟩ := c56_central_deletion_exists n i j S hi hij hn_lo hn_hi hno hS hSm
  refine c56_sixteen_pow_of_rising (i / 2) S x (by omega) hSm hdvd hodd ?_
  exact le_trans (Finset.prod_le_prod fun t _ => by omega) hprod

private def c56_oddPrimeCard (n : ℕ) : ℕ :=
  ((Finset.Icc 3 n).filter (fun p => p.Prime ∧ p % 2 = 1)).card

private lemma c56_oddPrimeCard_one : c56_oddPrimeCard 1 = 0 := by
  simp [c56_oddPrimeCard]

private lemma c56_oddPrimeCard_mono {a b : ℕ} (hab : a ≤ b) :
    c56_oddPrimeCard a ≤ c56_oddPrimeCard b := by
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, le_trans hp.1.2 hab⟩, hp.2⟩

private lemma c56_oddPrimeCard_two_mul (m : ℕ) :
    c56_oddPrimeCard (2 * m) = c56_oddPrimeCard (2 * m - 1) := by
  unfold c56_oddPrimeCard
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨⟨h1, h2⟩, hp, hodd⟩
    exact ⟨⟨h1, by omega⟩, hp, hodd⟩
  · intro ⟨⟨h1, h2⟩, hp, hodd⟩
    exact ⟨⟨h1, by omega⟩, hp, hodd⟩

private lemma c56_oddPrimeCard_step (f : ℕ → Bool) (hf : ∀ p, p.Prime → f p = true) (m s : ℕ)
    (hm : 1 ≤ m) (hs : c56_oddPrimeCard (2 * m - 1) ≤ s) :
    c56_oddPrimeCard (2 * m + 1) ≤ if f (2 * m + 1) = true then s + 1 else s := by
  unfold c56_oddPrimeCard at hs ⊢
  set S1 := (Finset.Icc 3 (2 * m - 1)).filter (fun p => p.Prime ∧ p % 2 = 1)
  set S2 := (Finset.Icc 3 (2 * m + 1)).filter (fun p => p.Prime ∧ p % 2 = 1)
  by_cases h : f (2 * m + 1) = true
  · simp only [h, ↓reduceIte]
    have hsub : S2 ⊆ insert (2 * m + 1) S1 := by
      intro p hp
      simp only [S2, S1, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, hp, hodd⟩
      by_cases heq : p = 2 * m + 1
      · exact Or.inl heq
      · exact Or.inr ⟨⟨h1, by omega⟩, hp, hodd⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by omega))
  · simp only [h]
    have hsub : S2 ⊆ S1 := by
      intro p hp
      simp only [S2, S1, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, hp, hodd⟩
      have hne : p ≠ 2 * m + 1 := fun heq => h (heq ▸ hf p hp)
      exact ⟨⟨h1, by omega⟩, hp, hodd⟩
    exact le_trans (Finset.card_le_card hsub) hs

private lemma c56_prime_check_dvd (p q : ℕ) (hp : p.Prime) (hq : 2 ≤ q) :
    (p == q || p % q != 0) = true := by
  by_cases h : p = q
  · simp [h]
  · have hnd : ¬ q ∣ p := fun hd => by
      rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2 <;> omega
    have hmod : p % q ≠ 0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
    simp [h, hmod]

private def c56_cand79 (x : ℕ) : Bool :=
  (x == 3 || x % 3 != 0) && (x == 5 || x % 5 != 0) && (x == 7 || x % 7 != 0) &&
  (x == 11 || x % 11 != 0) && (x == 13 || x % 13 != 0) && (x == 17 || x % 17 != 0) &&
  (x == 19 || x % 19 != 0) && (x == 23 || x % 23 != 0) && (x == 29 || x % 29 != 0) &&
  (x == 31 || x % 31 != 0) && (x == 37 || x % 37 != 0) && (x == 41 || x % 41 != 0) &&
  (x == 43 || x % 43 != 0) && (x == 47 || x % 47 != 0) && (x == 53 || x % 53 != 0) &&
  (x == 59 || x % 59 != 0) && (x == 61 || x % 61 != 0) && (x == 67 || x % 67 != 0) &&
  (x == 71 || x % 71 != 0) && (x == 73 || x % 73 != 0) && (x == 79 || x % 79 != 0)

private lemma c56_cand79_of_prime (p : ℕ) (hp : p.Prime) : c56_cand79 p = true := by
  have h : ∀ q, 2 ≤ q → (p == q || p % q != 0) = true := fun q hq => c56_prime_check_dvd p q hp hq
  simp only [c56_cand79, h 3 (by norm_num), h 5 (by norm_num), h 7 (by norm_num),
    h 11 (by norm_num), h 13 (by norm_num), h 17 (by norm_num), h 19 (by norm_num),
    h 23 (by norm_num), h 29 (by norm_num), h 31 (by norm_num), h 37 (by norm_num),
    h 41 (by norm_num), h 43 (by norm_num), h 47 (by norm_num), h 53 (by norm_num),
    h 59 (by norm_num), h 61 (by norm_num), h 67 (by norm_num), h 71 (by norm_num),
    h 73 (by norm_num), h 79 (by norm_num), Bool.and_self]

private def c56_strip2 : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 == 0 then c56_strip2 fuel (x / 2) else x

private lemma c56_strip2_spec (fuel x : ℕ) (hx : 1 ≤ x) :
    ∃ a : ℕ, 2 ^ a * c56_strip2 fuel x = x ∧ 1 ≤ c56_strip2 fuel x := by
  induction fuel generalizing x with
  | zero => exact ⟨0, by simp [c56_strip2], hx⟩
  | succ fuel ih =>
    simp only [c56_strip2]
    by_cases h : (x % 2 == 0) = true
    · simp only [h, ↓reduceIte]
      have hmod : x % 2 = 0 := by simpa using h
      have hx2 : 1 ≤ x / 2 := by omega
      obtain ⟨a, ha, hpos⟩ := ih (x / 2) hx2
      refine ⟨a + 1, ?_, hpos⟩
      calc 2 ^ (a + 1) * c56_strip2 fuel (x / 2)
          = 2 * (2 ^ a * c56_strip2 fuel (x / 2)) := by rw [pow_succ']; ring
        _ = 2 * (x / 2) := by rw [ha]
        _ = x := by omega
    · simp only [h]
      exact ⟨0, by simp, hx⟩

private def c56_oddFac : ℕ → ℕ
  | 0 => 1
  | n + 1 => c56_strip2 (n + 1) (n + 1) * c56_oddFac n

private lemma c56_oddFac_spec (n : ℕ) :
    ∃ a : ℕ, 2 ^ a * c56_oddFac n = n.factorial ∧ 1 ≤ c56_oddFac n := by
  induction n with
  | zero => exact ⟨0, by simp [c56_oddFac], by simp [c56_oddFac]⟩
  | succ n ih =>
    obtain ⟨a1, ha1, hp1⟩ := c56_strip2_spec (n + 1) (n + 1) (by omega)
    obtain ⟨a2, ha2, hp2⟩ := ih
    refine ⟨a1 + a2, ?_, ?_⟩
    · simp only [c56_oddFac, Nat.factorial_succ]
      calc 2 ^ (a1 + a2) * (c56_strip2 (n + 1) (n + 1) * c56_oddFac n)
          = (2 ^ a1 * c56_strip2 (n + 1) (n + 1)) * (2 ^ a2 * c56_oddFac n) := by
            rw [pow_add]; ring
        _ = (n + 1) * n.factorial := by rw [ha1, ha2]
    · simp only [c56_oddFac]
      exact Nat.mul_pos hp1 hp2

private lemma c56_odd_dvd_fac_le_oddFac (n x : ℕ) (hdvd : x ∣ n.factorial) (hodd : x % 2 = 1) :
    x ≤ c56_oddFac n := by
  obtain ⟨a, ha, hpos⟩ := c56_oddFac_spec n
  rw [← ha] at hdvd
  have hcop : Nat.Coprime x (2 ^ a) :=
    Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
  exact Nat.le_of_dvd hpos (hcop.dvd_of_dvd_mul_left hdvd)

private def c56_risingProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => c56_risingProd a r * (a + 2 * r)

private lemma c56_risingProd_eq (a r : ℕ) :
    c56_risingProd a r = ∏ t ∈ Finset.range r, (a + 2 * t) := by
  induction r with
  | zero => simp [c56_risingProd]
  | succ r ih => rw [c56_risingProd, Finset.prod_range_succ, ih]

private lemma c56_central_of_rising_gt (n i j S : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1)
    (hS : c56_oddPrimeCard i ≤ S) (hSm : S ≤ i / 2)
    (hgt : c56_oddFac (i / 2 - 1) < c56_risingProd (i + 3 + i % 2) (i / 2 - S)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hdvd, hodd, hprod⟩ := c56_central_deletion_exists n i j S hi hij hn_lo hn_hi hno hS hSm
  have hle : x ≤ c56_oddFac (i / 2 - 1) := c56_odd_dvd_fac_le_oddFac (i / 2 - 1) x hdvd hodd
  rw [← c56_risingProd_eq] at hprod
  omega

private lemma c56_central_of_pow16_gt (n i j S : ℕ) (hi : 3 ≤ i) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1)
    (hS : c56_oddPrimeCard i ≤ S) (hSm : S ≤ i / 2)
    (hgt : 2 * (2 * (i / 2) + 1) * (4 * (i / 2)) ^ S < 16 ^ (i / 2)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno
  push Not at hno
  have hle := c56_central_pow_16_bound n i j S hi hij hn_lo hn_hi hno hS hSm
  omega

private def c56_scanRising5 (f : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, s, _ => some s
  | fuel + 1, m, s, ofac =>
    let s1 := if f (2 * m + 1) then s + 1 else s
    if s ≤ m && ofac < c56_risingProd (2 * m + 3) (m - s) &&
       s1 ≤ m && ofac < c56_risingProd (2 * m + 5) (m - s1) then
      c56_scanRising5 f fuel (m + 1) s1 (c56_strip2 m m * ofac)
    else none

private lemma c56_scanRising5_sound (f : ℕ → Bool) (hf : ∀ p, p.Prime → f p = true)
    (fuel m0 s0 s_end : ℕ) (hm0 : 1 ≤ m0)
    (hs0 : c56_oddPrimeCard (2 * m0 - 1) ≤ s0)
    (hok : c56_scanRising5 f fuel m0 s0 (c56_oddFac (m0 - 1)) = some s_end) :
    c56_oddPrimeCard (2 * (m0 + fuel) - 1) ≤ s_end ∧
      ∀ m, m0 ≤ m → m < m0 + fuel →
        (∃ S, c56_oddPrimeCard (2 * m) ≤ S ∧ S ≤ m ∧
          c56_oddFac (m - 1) < c56_risingProd (2 * m + 3) (m - S)) ∧
        (∃ S, c56_oddPrimeCard (2 * m + 1) ≤ S ∧ S ≤ m ∧
          c56_oddFac (m - 1) < c56_risingProd (2 * m + 5) (m - S)) := by
  induction fuel generalizing m0 s0 with
  | zero =>
    simp only [c56_scanRising5, Option.some.injEq] at hok
    subst hok
    exact ⟨by simpa using hs0, fun m h1 h2 => by omega⟩
  | succ fuel ih =>
    dsimp only [c56_scanRising5] at hok
    set s1 := if f (2 * m0 + 1) = true then s0 + 1 else s0
    by_cases hcond : (decide (s0 ≤ m0) &&
        decide (c56_oddFac (m0 - 1) < c56_risingProd (2 * m0 + 3) (m0 - s0)) &&
        decide (s1 ≤ m0) &&
        decide (c56_oddFac (m0 - 1) < c56_risingProd (2 * m0 + 5) (m0 - s1))) = true
    · simp only [hcond] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hs0m, hgt0⟩, hs1m⟩, hgt1⟩
      have hstep : c56_oddPrimeCard (2 * (m0 + 1) - 1) ≤ s1 := by
        have := c56_oddPrimeCard_step f hf m0 s0 hm0 hs0
        rwa [show 2 * (m0 + 1) - 1 = 2 * m0 + 1 by omega]
      have hofac : c56_strip2 m0 m0 * c56_oddFac (m0 - 1) = c56_oddFac m0 := by
        conv_rhs => rw [show m0 = (m0 - 1) + 1 by omega]
        simp [c56_oddFac, show m0 - 1 + 1 = m0 by omega]
      rw [hofac] at hok
      have hres := ih (m0 + 1) s1 (by omega) hstep (by simpa [Nat.add_sub_cancel] using hok)
      refine ⟨?_, ?_⟩
      · simpa [show m0 + 1 + fuel = m0 + (fuel + 1) by omega] using hres.1
      · intro m hm1 hm2
        by_cases hmeq : m = m0
        · subst hmeq
          refine ⟨⟨s0, ?_, hs0m, hgt0⟩, ⟨s1, ?_, hs1m, hgt1⟩⟩
          · rw [c56_oddPrimeCard_two_mul]; exact hs0
          · rwa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hstep
        · exact hres.2 m (by omega) (by omega)
    · simp only [hcond] at hok
      cases hok

private lemma c57_block_pow_lt_pow16 (m S a b : ℕ) (hm : 1 ≤ m) (hb : 0 < b)
    (hpow : (4 * m) ^ b ≤ 2 ^ a) (hlin : a * (S + 1) ≤ b * (4 * m - 1)) :
    2 * (2 * m + 1) * (4 * m) ^ S < 16 ^ m := by
  have h1 : 2 * m + 1 < 4 * m := by omega
  have hpos : 0 < (4 * m) ^ S := Nat.pow_pos (by omega)
  have hmul : 2 * (2 * m + 1) * (4 * m) ^ S < 2 * (4 * m) ^ (S + 1) := by
    calc 2 * (2 * m + 1) * (4 * m) ^ S
        < 2 * (4 * m) * (4 * m) ^ S :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h1 (by omega)) hpos
      _ = 2 * ((4 * m) * (4 * m) ^ S) := by ring
      _ = 2 * (4 * m) ^ (S + 1) := by rw [pow_succ']
  have hbase : (4 * m) ^ (S + 1) ≤ 2 ^ (4 * m - 1) := by
    by_contra hgt
    have hlt : 2 ^ (4 * m - 1) < (4 * m) ^ (S + 1) := Nat.lt_of_not_ge hgt
    have hlt_b : (2 ^ (4 * m - 1)) ^ b < ((4 * m) ^ (S + 1)) ^ b :=
      Nat.pow_lt_pow_left hlt (by omega)
    have hle_b : ((4 * m) ^ (S + 1)) ^ b ≤ (2 ^ (4 * m - 1)) ^ b := by
      calc ((4 * m) ^ (S + 1)) ^ b
          = ((4 * m) ^ b) ^ (S + 1) := by rw [pow_right_comm]
        _ ≤ (2 ^ a) ^ (S + 1) := Nat.pow_le_pow_left hpow (S + 1)
        _ = 2 ^ (a * (S + 1)) := by rw [← pow_mul]
        _ ≤ 2 ^ (b * (4 * m - 1)) := Nat.pow_le_pow_right (by omega) hlin
        _ = (2 ^ (4 * m - 1)) ^ b := by rw [mul_comm b (4 * m - 1), pow_mul]
    exact Nat.not_lt_of_ge hle_b hlt_b
  have h2pow : 2 * 2 ^ (4 * m - 1) = 16 ^ m := by
    have h4m : 4 * m - 1 + 1 = 4 * m := by omega
    calc 2 * 2 ^ (4 * m - 1)
        = 2 ^ (4 * m - 1 + 1) := by rw [pow_succ']
      _ = 2 ^ (4 * m) := by rw [h4m]
      _ = (2 ^ 4) ^ m := by rw [pow_mul]
      _ = 16 ^ m := by norm_num
  have hle2 : 2 * (4 * m) ^ (S + 1) ≤ 2 * 2 ^ (4 * m - 1) :=
    Nat.mul_le_mul_left 2 hbase
  omega

private lemma c57_central_of_rising5 (fuel m0 s0 s_end : ℕ)
    (hm0 : 2 ≤ m0) (hs0 : c56_oddPrimeCard (2 * m0 - 1) ≤ s0)
    (hok : c56_scanRising5 c56_cand79 fuel m0 s0 (c56_oddFac (m0 - 1)) = some s_end) :
    c56_oddPrimeCard (2 * (m0 + fuel) - 1) ≤ s_end ∧
      ∀ n i j, 2 * m0 ≤ i → i < 2 * (m0 + fuel) → i < j →
        2 * j ≤ n → n ≤ 2 * j + 1 →
        ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hscan := c56_scanRising5_sound c56_cand79 c56_cand79_of_prime fuel m0 s0 s_end
    (by omega) hs0 hok
  refine ⟨hscan.1, fun n i j hi1 hi2 hij hn_lo hn_hi => ?_⟩
  have hm := hscan.2 (i / 2) (by omega) (by omega)
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rcases hm.1 with ⟨S, hS, hSm, hgt⟩
    have hk : 2 * k / 2 = k := by omega
    have hmod : 2 * k % 2 = 0 := by omega
    rw [hk] at hS hSm hgt
    exact c56_central_of_rising_gt n (2 * k) j S (by omega) hij hn_lo hn_hi
      hS (by omega) (by rw [hk, hmod]; simpa using hgt)
  · rcases hm.2 with ⟨S, hS, hSm, hgt⟩
    have hk : (2 * k + 1) / 2 = k := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [hk] at hS hSm hgt
    exact c56_central_of_rising_gt n (2 * k + 1) j S (by omega) hij hn_lo hn_hi
      hS (by omega) (by rw [hk, hmod]; simpa [Nat.add_assoc] using hgt)

private lemma c59_pow_mul_descFactorial_lt (n i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (hjn : j < n) :
    n ^ i * j.descFactorial i < n.descFactorial i * j ^ i := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, pow_two]
    have h1 : n * (j - 1) < (n - 1) * j := by
      have h1a : n * (j - 1) + n = n * j := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right n (by omega))
      have h1b : (n - 1) * j + j = n * j := by
        rw [Nat.mul_sub_right_distrib, one_mul]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega))
      omega
    have hnj : 0 < n * j := Nat.mul_pos (by omega) (by omega)
    calc n * n * ((j - 1) * j)
        = (n * (j - 1)) * (n * j) := by ring
      _ < ((n - 1) * j) * (n * j) := Nat.mul_lt_mul_of_pos_right h1 hnj
      _ = (n - 1) * n * (j * j) := by ring
  | succ k hk ih =>
    have hkj : k < j := by omega
    have ih' := ih hkj
    have hstep : n * (j - k) ≤ (n - k) * j := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
      have hkn : k * j ≤ n * k := by
        calc k * j ≤ k * n := Nat.mul_le_mul_left k hjn.le
          _ = n * k := mul_comm k n
      exact Nat.sub_le_sub_left hkn (n * j)
    have hpos : 0 < n * (j - k) := Nat.mul_pos (by omega) (by omega)
    rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc n ^ k * n * ((j - k) * j.descFactorial k)
        = (n ^ k * j.descFactorial k) * (n * (j - k)) := by ring
      _ < (n.descFactorial k * j ^ k) * (n * (j - k)) := Nat.mul_lt_mul_of_pos_right ih' hpos
      _ ≤ (n.descFactorial k * j ^ k) * ((n - k) * j) := Nat.mul_le_mul_left _ hstep
      _ = (n - k) * n.descFactorial k * (j ^ k * j) := by ring

private lemma c59_pow_mul_choose_lt (n i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (hjn : j < n) :
    n ^ i * j.choose i < n.choose i * j ^ i := by
  have hdesc := c59_pow_mul_descFactorial_lt n i j hi hij hjn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have h1 : i.factorial * (n ^ i * j.choose i) < i.factorial * (n.choose i * j ^ i) := by
    calc i.factorial * (n ^ i * j.choose i)
        = n ^ i * (i.factorial * j.choose i) := by ring
      _ < i.factorial * n.choose i * j ^ i := hdesc
      _ = i.factorial * (n.choose i * j ^ i) := by ring
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma c59_interior_smooth_power_bound (n i j : ℕ)
    (hi : 2 ≤ i) (hij : i < j) (hjn : j < n)
    (hno : ∀ p, Nat.Prime p → i ≤ p → ¬ p ∣ (n.choose i).gcd (n.choose j)) :
    n ^ (i - ((Finset.range i).filter Nat.Prime).card) < j ^ i := by
  have hni_pos : 0 < n.choose i := Nat.choose_pos (by omega)
  have hji_pos : 0 < j.choose i := Nat.choose_pos (by omega)
  have hfac_n : ∏ p ∈ (n.choose i).primeFactors, p ^ (n.choose i).factorization p = n.choose i := by
    have h := Nat.prod_factorization_pow_eq_self hni_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hfac_j : ∏ p ∈ (j.choose i).primeFactors, p ^ (j.choose i).factorization p = j.choose i := by
    have h := Nat.prod_factorization_pow_eq_self hji_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hsplit : (∏ p ∈ (n.choose i).primeFactors.filter (fun p => p < i),
        p ^ (n.choose i).factorization p) *
      (∏ p ∈ (n.choose i).primeFactors.filter (fun p => ¬ p < i),
        p ^ (n.choose i).factorization p) = n.choose i := by
    rw [Finset.prod_filter_mul_prod_filter_not, hfac_n]
  have hsub_lt : (n.choose i).primeFactors.filter (fun p => p < i) ⊆
      (Finset.range i).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  have hbound_lt : ∏ p ∈ (n.choose i).primeFactors.filter (fun p => p < i),
      p ^ (n.choose i).factorization p ≤ n ^ ((Finset.range i).filter Nat.Prime).card := by
    calc ∏ p ∈ (n.choose i).primeFactors.filter (fun p => p < i),
            p ^ (n.choose i).factorization p
        ≤ ∏ _p ∈ (n.choose i).primeFactors.filter (fun p => p < i), n := by
          apply Finset.prod_le_prod
          intro p hp
          simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
          calc p ^ (n.choose i).factorization p
              ≤ p ^ Nat.log p n :=
                Nat.pow_le_pow_right hp.1.1.pos Nat.factorization_choose_le_log
            _ ≤ n := Nat.pow_log_le_self p (by omega)
      _ = n ^ ((n.choose i).primeFactors.filter (fun p => p < i)).card := by
          rw [Finset.prod_const]
      _ ≤ n ^ ((Finset.range i).filter Nat.Prime).card :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub_lt)
  have hsub_ge : (n.choose i).primeFactors.filter (fun p => ¬ p < i) ⊆ (j.choose i).primeFactors := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, not_lt] at hp ⊢
    have hp_prime := hp.1.1
    have hval_le := c46_rough_val_le n i j p (by omega) (by omega) hp_prime (hno p hp_prime hp.2)
    have h1_n : 1 ≤ (n.choose i).factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hni_pos.ne').mp hp.1.2.1
    have h1_j : 1 ≤ (j.choose i).factorization p := by
      rw [Nat.factorization_def _ hp_prime] at h1_n ⊢
      exact le_trans h1_n hval_le
    exact ⟨hp_prime, (hp_prime.dvd_iff_one_le_factorization hji_pos.ne').mpr h1_j, hji_pos.ne'⟩
  have hbound_ge : ∏ p ∈ (n.choose i).primeFactors.filter (fun p => ¬ p < i),
      p ^ (n.choose i).factorization p ≤ j.choose i := by
    calc ∏ p ∈ (n.choose i).primeFactors.filter (fun p => ¬ p < i),
            p ^ (n.choose i).factorization p
        ≤ ∏ p ∈ (n.choose i).primeFactors.filter (fun p => ¬ p < i),
            p ^ (j.choose i).factorization p := by
          apply Finset.prod_le_prod
          intro p hp
          simp only [Finset.mem_filter, Nat.mem_primeFactors, not_lt] at hp
          have hp_prime := hp.1.1
          have hval_le := c46_rough_val_le n i j p (by omega) (by omega) hp_prime (hno p hp_prime hp.2)
          rw [Nat.factorization_def _ hp_prime, Nat.factorization_def _ hp_prime]
          exact Nat.pow_le_pow_right hp_prime.pos hval_le
      _ ≤ ∏ p ∈ (j.choose i).primeFactors, p ^ (j.choose i).factorization p := by
          apply Finset.prod_le_prod_of_subset_of_one_le hsub_ge
          intro p hp _
          exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      _ = j.choose i := hfac_j
  have hchoose_le : n.choose i ≤ n ^ ((Finset.range i).filter Nat.Prime).card * j.choose i := by
    rw [← hsplit]
    exact Nat.mul_le_mul hbound_lt hbound_ge
  have hcard_le : ((Finset.range i).filter Nat.Prime).card ≤ i := by
    calc ((Finset.range i).filter Nat.Prime).card ≤ (Finset.range i).card := Finset.card_filter_le _ _
      _ = i := Finset.card_range i
  have hlt := c59_pow_mul_choose_lt n i j hi hij hjn
  set c := ((Finset.range i).filter Nat.Prime).card
  have hpow_split : n ^ c * n ^ (i - c) = n ^ i := by
    rw [← pow_add, Nat.add_sub_of_le hcard_le]
  have h1 : (n ^ c * j.choose i) * n ^ (i - c) < (n ^ c * j.choose i) * j ^ i := by
    calc (n ^ c * j.choose i) * n ^ (i - c)
        = (n ^ c * n ^ (i - c)) * j.choose i := by ring
      _ = n ^ i * j.choose i := by rw [hpow_split]
      _ < n.choose i * j ^ i := hlt
      _ ≤ (n ^ c * j.choose i) * j ^ i := Nat.mul_le_mul_right _ hchoose_le
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma c59_erdos699_i_le_2 (n i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hij : i < j) (hjn : j < n) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hg_ne1 : (n.choose i).gcd (n.choose j) ≠ 1 := by
    intro hcop
    have hmul : n.choose j * j.choose i = n.choose i * (n - i).choose (j - i) :=
      Nat.choose_mul (by omega)
    have hdvd_prod : n.choose i ∣ n.choose j * j.choose i :=
      ⟨(n - i).choose (j - i), hmul⟩
    have hdvd_ji : n.choose i ∣ j.choose i :=
      (Nat.coprime_iff_gcd_eq_one.mpr hcop).dvd_of_dvd_mul_left hdvd_prod
    have hji_pos : 0 < j.choose i := Nat.choose_pos (by omega)
    have hle : n.choose i ≤ j.choose i := Nat.le_of_dvd hji_pos hdvd_ji
    have hlt : j.choose i < n.choose i := by
      have hi_cases : i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl
      · simp only [Nat.choose_one_right]
        exact hjn
      · have h2j : j.descFactorial 2 = 2 * j.choose 2 := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
        have h2n : n.descFactorial 2 = 2 * n.choose 2 := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at h2j h2n
        have h1 : j - 1 < n - 1 := by omega
        have h2 : j - 0 < n - 0 := by omega
        have hmul_lt : (j - 1) * (j - 0) < (n - 1) * (n - 0) :=
          calc (j - 1) * (j - 0)
              < (n - 1) * (j - 0) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
            _ < (n - 1) * (n - 0) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
        omega
    omega
  rcases Nat.exists_prime_and_dvd hg_ne1 with ⟨p, hp, hpdvd⟩
  exact ⟨p, hp, le_trans hi2 hp.two_le, hpdvd⟩

private lemma c59_erdos699_of_smooth_power_ge (n i j : ℕ)
    (hi : 2 ≤ i) (hij : i < j) (hjn : j < n)
    (hge : j ^ i ≤ n ^ (i - ((Finset.range i).filter Nat.Prime).card)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hno
  push Not at hno
  have hlt := c59_interior_smooth_power_bound n i j hi hij hjn hno
  omega

private lemma c59_erdos699_of_prime_in_Ioc (n i j p : ℕ)
    (hij : i < j) (hn : 2 * j ≤ n) (hp : Nat.Prime p)
    (hlo : n - i < p) (hhi : p ≤ n) :
    ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have hdvd_choose : ∀ k, k < p → n - k < p → k ≤ n → p ∣ n.choose k := by
    intro k hkp hnk hkn
    have hfac : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkn
    have hpn : p ∣ n.factorial := hp.dvd_factorial.mpr hhi
    rw [← hfac] at hpn
    have hnk_ndvd : ¬ p ∣ (n - k).factorial := by
      rw [hp.dvd_factorial]
      omega
    have hk_ndvd : ¬ p ∣ k.factorial := by
      rw [hp.dvd_factorial]
      omega
    have h1 : p ∣ n.choose k * k.factorial := (hp.dvd_mul.mp hpn).resolve_right hnk_ndvd
    exact (hp.dvd_mul.mp h1).resolve_right hk_ndvd
  have hpi : p ∣ n.choose i := hdvd_choose i (by omega) hlo (by omega)
  have hpj : p ∣ n.choose j := hdvd_choose j (by omega) (by omega) (by omega)
  exact ⟨p, hp, by omega, Nat.dvd_gcd hpi hpj⟩

private def c60_oddTreeCount (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, x => if f (2 * x + 1) then 1 else 0
  | d + 1, x => c60_oddTreeCount f d x + c60_oddTreeCount f d (x + 2 ^ d)

private lemma c60_oddTreeCount_sound (f : ℕ → Bool) (hf : ∀ p, p.Prime → f p = true) :
    ∀ d x s, 1 ≤ x → c56_oddPrimeCard (2 * x - 1) ≤ s →
      c56_oddPrimeCard (2 * (x + 2 ^ d) - 1) ≤ s + c60_oddTreeCount f d x
  | 0, x, s, hx, hs => by
    have hstep := c56_oddPrimeCard_step f hf x s hx hs
    have h1 : 2 * (x + 2 ^ 0) - 1 = 2 * x + 1 := by omega
    rw [h1]
    simp only [c60_oddTreeCount]
    cases hf_val : f (2 * x + 1) <;> simp_all
  | d + 1, x, s, hx, hs => by
    have h1 := c60_oddTreeCount_sound f hf d x s hx hs
    have hx2 : 1 ≤ x + 2 ^ d := Nat.le_trans hx (Nat.le_add_right x (2 ^ d))
    have h2 := c60_oddTreeCount_sound f hf d (x + 2 ^ d) (s + c60_oddTreeCount f d x) hx2 h1
    have heq : 2 * (x + 2 ^ (d + 1)) - 1 = 2 * (x + 2 ^ d + 2 ^ d) - 1 := by
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    rw [heq]
    simp only [c60_oddTreeCount]
    omega

private lemma c60_oddPrimeCard_29 : c56_oddPrimeCard 29 ≤ 9 := by
  have h0 : c56_oddPrimeCard (2 * 1 - 1) ≤ 0 := by
    simpa using le_of_eq c56_oddPrimeCard_one
  have h1 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 3 1 0 (by omega) h0
  have h2 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 2 9 _ (by omega) h1
  have h3 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 1 13 _ (by omega) h2
  have hsum : 0 + c60_oddTreeCount c56_cand79 3 1 + c60_oddTreeCount c56_cand79 2 9 +
      c60_oddTreeCount c56_cand79 1 13 = 9 := by rfl
  exact le_trans h3 (le_of_eq hsum)

private lemma c60_oddPrimeCard_255 : c56_oddPrimeCard 255 ≤ 53 := by
  have h0 : c56_oddPrimeCard (2 * 1 - 1) ≤ 0 := by
    simpa using le_of_eq c56_oddPrimeCard_one
  have h1 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 6 1 0 (by omega) h0
  have h2 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 5 65 _ (by omega) h1
  have h3 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 4 97 _ (by omega) h2
  have h4 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 3 113 _ (by omega) h3
  have h5 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 2 121 _ (by omega) h4
  have h6 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 1 125 _ (by omega) h5
  have h7 := c60_oddTreeCount_sound c56_cand79 c56_cand79_of_prime 0 127 _ (by omega) h6
  have hsum : 0 + c60_oddTreeCount c56_cand79 6 1 + c60_oddTreeCount c56_cand79 5 65 +
      c60_oddTreeCount c56_cand79 4 97 + c60_oddTreeCount c56_cand79 3 113 +
      c60_oddTreeCount c56_cand79 2 121 + c60_oddTreeCount c56_cand79 1 125 +
      c60_oddTreeCount c56_cand79 0 127 = 53 := by rfl
  exact le_trans h7 (le_of_eq hsum)

private def c60_checkBlocks (f : ℕ → Bool) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Option ℕ
  | [], x, _ => some x
  | (x_next, d, s_hi, a, b) :: rest, x, s =>
    match (decide (x + 2 ^ d = x_next) &&
           decide (s + c60_oddTreeCount f d x ≤ s_hi) &&
           decide (0 < b) &&
           decide ((4 * (x_next - 1)) ^ b ≤ 2 ^ a) &&
           decide (s_hi ≤ x) &&
           decide (a * (s_hi + 1) ≤ b * (4 * x - 1))) with
    | true => c60_checkBlocks f rest x_next s_hi
    | false => none

private lemma c60_checkBlocks_sound (f : ℕ → Bool) (hf : ∀ p, p.Prime → f p = true) :
    ∀ (blks : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (x s x_end : ℕ),
      2 ≤ x →
      c56_oddPrimeCard (2 * x - 1) ≤ s →
      c60_checkBlocks f blks x s = some x_end →
      ∀ n i j, 2 * x ≤ i → i < 2 * x_end → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
        ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j)
  | [], x, _, x_end, _, _, hok => by
    simp only [c60_checkBlocks, Option.some.injEq] at hok
    intro n i j hi1 hi2
    omega
  | (x_next, d, s_hi, a, b) :: rest, x, s, x_end, hx, hs, hok => by
    simp only [c60_checkBlocks] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hstep, hsle⟩, hb⟩, hpow⟩, hshix⟩, hlin⟩
      have hcard_next : c56_oddPrimeCard (2 * x_next - 1) ≤ s_hi := by
        have htc := c60_oddTreeCount_sound f hf d x s (by omega) hs
        rw [hstep] at htc
        exact le_trans htc hsle
      have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
      have hx_next : 2 ≤ x_next := by omega
      have hrest := c60_checkBlocks_sound f hf rest x_next s_hi x_end hx_next hcard_next hok
      intro n i j hi1 hi2 hij hn_lo hn_hi
      by_cases hlt : i < 2 * x_next
      · have hm_lo : x ≤ i / 2 := by omega
        have hm_hi : i / 2 ≤ x_next - 1 := by omega
        have hi3 : 3 ≤ i := by omega
        have hS_i : c56_oddPrimeCard i ≤ s_hi :=
          le_trans (c56_oddPrimeCard_mono (by omega)) hcard_next
        have hSm : s_hi ≤ i / 2 := by omega
        have hpow_m : (4 * (i / 2)) ^ b ≤ 2 ^ a :=
          le_trans (Nat.pow_le_pow_left (by omega) b) hpow
        have hlin_m : a * (s_hi + 1) ≤ b * (4 * (i / 2) - 1) :=
          le_trans hlin (Nat.mul_le_mul_left b (by omega))
        have hgt := c57_block_pow_lt_pow16 (i / 2) s_hi a b (by omega) hb hpow_m hlin_m
        exact c56_central_of_pow16_gt n i j s_hi hi3 hij hn_lo hn_hi hS_i hSm hgt
      · exact hrest n i j (by omega) hi2 hij hn_lo hn_hi
    · cases hok

private lemma c60_central_i31_255 (n i j : ℕ)
    (hi1 : 31 ≤ i) (hi2 : i ≤ 255) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hc1 := c57_central_of_rising5 15 15 9 16 (by omega) c60_oddPrimeCard_29 (by rfl)
  have hc2 := c57_central_of_rising5 15 30 16 23 (by omega) hc1.1 (by rfl)
  have hc3 := c57_central_of_rising5 15 45 23 29 (by omega) hc2.1 (by rfl)
  have hc4 := c57_central_of_rising5 10 60 29 33 (by omega) hc3.1 (by rfl)
  have hc5 := c57_central_of_rising5 10 70 33 36 (by omega) hc4.1 (by rfl)
  have hc6 := c57_central_of_rising5 10 80 36 40 (by omega) hc5.1 (by rfl)
  have hc7 := c57_central_of_rising5 10 90 40 45 (by omega) hc6.1 (by rfl)
  have hok8 : c60_checkBlocks c56_cand79 [(102, 1, 45, 26, 3), (104, 1, 45, 35, 4), (108, 2, 46, 35, 4), (112, 2, 47, 44, 5), (116, 2, 49, 62, 7), (118, 1, 50, 9, 1), (120, 1, 51, 9, 1), (124, 2, 52, 9, 1), (128, 2, 53, 9, 1)] 100 45 = some 128 := by rfl
  have hc8 := c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 100 45 128 (by omega) hc7.1 hok8
  by_cases h1 : i < 60
  · exact hc1.2 n i j (by omega) h1 hij hn_lo hn_hi
  · by_cases h2 : i < 90
    · exact hc2.2 n i j (by omega) h2 hij hn_lo hn_hi
    · by_cases h3 : i < 120
      · exact hc3.2 n i j (by omega) h3 hij hn_lo hn_hi
      · by_cases h4 : i < 140
        · exact hc4.2 n i j (by omega) h4 hij hn_lo hn_hi
        · by_cases h5 : i < 160
          · exact hc5.2 n i j (by omega) h5 hij hn_lo hn_hi
          · by_cases h6 : i < 180
            · exact hc6.2 n i j (by omega) h6 hij hn_lo hn_hi
            · by_cases h7 : i < 200
              · exact hc7.2 n i j (by omega) h7 hij hn_lo hn_hi
              · exact hc8 n i j (by omega) (by omega) hij hn_lo hn_hi

private lemma c61_kummer_mod_le_of_not_dvd_choose (n j p e : ℕ) (hp : Nat.Prime p)
    (hjn : j ≤ n) (hndvd : ¬ p ∣ n.choose j) : j % p ^ e ≤ n % p ^ e := by
  induction e generalizing n j with
  | zero => rw [pow_zero, Nat.mod_one, Nat.mod_one]
  | succ e ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hluc : n.choose j ≡ (n % p).choose (j % p) * (n / p).choose (j / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hne : ((n % p).choose (j % p) * (n / p).choose (j / p)) % p ≠ 0 := by
      rw [← hluc]
      exact fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hmod_le : j % p ≤ n % p := by
      by_cases h : j % p ≤ n % p
      · exact h
      · have hlt : n % p < j % p := Nat.lt_of_not_le h
        have h0 : (n % p).choose (j % p) = 0 := Nat.choose_eq_zero_of_lt hlt
        rw [h0, zero_mul, Nat.zero_mod] at hne
        exact absurd rfl hne
    have hndvd_div : ¬ p ∣ (n / p).choose (j / p) := by
      intro hd
      have hmul : p ∣ (n % p).choose (j % p) * (n / p).choose (j / p) := dvd_mul_of_dvd_right hd _
      exact hne (Nat.mod_eq_zero_of_dvd hmul)
    have hdiv_le : (j / p) % p ^ e ≤ (n / p) % p ^ e :=
      ih (n / p) (j / p) (Nat.div_le_div_right hjn) hndvd_div
    have hdecomp : ∀ x : ℕ, x % p ^ (e + 1) = x % p + p * ((x / p) % p ^ e) := by
      intro x
      have h1 : x = p ^ (e + 1) * ((x / p) / p ^ e) + (x % p + p * ((x / p) % p ^ e)) := by
        have hd1 : p * (x / p) + x % p = x := Nat.div_add_mod x p
        have hd2 : p ^ e * ((x / p) / p ^ e) + (x / p) % p ^ e = x / p :=
          Nat.div_add_mod (x / p) (p ^ e)
        calc x = p * (x / p) + x % p := hd1.symm
          _ = p * (p ^ e * ((x / p) / p ^ e) + (x / p) % p ^ e) + x % p := by rw [hd2]
          _ = p ^ (e + 1) * ((x / p) / p ^ e) + (x % p + p * ((x / p) % p ^ e)) := by
              rw [pow_succ']; ring
      have hlt : x % p + p * ((x / p) % p ^ e) < p ^ (e + 1) := by
        have hr : x % p < p := Nat.mod_lt x hp.pos
        have hq : (x / p) % p ^ e + 1 ≤ p ^ e := Nat.mod_lt _ (pow_pos hp.pos e)
        calc x % p + p * ((x / p) % p ^ e)
            < p + p * ((x / p) % p ^ e) := Nat.add_lt_add_right hr _
          _ = p * ((x / p) % p ^ e + 1) := by ring
          _ ≤ p * p ^ e := Nat.mul_le_mul_left p hq
          _ = p ^ (e + 1) := (pow_succ' p e).symm
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdecomp j, hdecomp n]
    exact Nat.add_le_add hmod_le (Nat.mul_le_mul_left p hdiv_le)

private lemma c64b_checkBlocks_card (f : ℕ → Bool) (hf : ∀ p, p.Prime → f p = true) :
    ∀ (blks : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (x s x_end s_end : ℕ),
      2 ≤ x →
      c56_oddPrimeCard (2 * x - 1) ≤ s →
      (∀ b ∈ blks, True) →
      c60_checkBlocks f blks x s = some x_end →
      (blks.getLast?.map (fun t => t.2.2.1)).getD s = s_end →
      c56_oddPrimeCard (2 * x_end - 1) ≤ s_end
  | [], x, s, x_end, s_end, _, hs, _, hok, hlast => by
    simp only [c60_checkBlocks, Option.some.injEq, List.getLast?_nil, Option.map_none,
      Option.getD_none] at hok hlast
    subst hok; subst hlast; exact hs
  | (x_next, d, s_hi, a, b) :: rest, x, s, x_end, s_end, hx, hs, _, hok, hlast => by
    simp only [c60_checkBlocks] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hstep, hsle⟩, _⟩, _⟩, _⟩, _⟩
      have hcard_next : c56_oddPrimeCard (2 * x_next - 1) ≤ s_hi := by
        have htc := c60_oddTreeCount_sound f hf d x s (by omega) hs
        rw [hstep] at htc
        exact le_trans htc hsle
      have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
      cases rest with
      | nil =>
        simp only [c60_checkBlocks, Option.some.injEq] at hok
        simp only [List.getLast?_singleton, Option.map_some, Option.getD_some] at hlast
        subst hok; subst hlast; exact hcard_next
      | cons r rs =>
        have hlast' : ((r :: rs).getLast?.map (fun t => t.2.2.1)).getD s_hi = s_end := by
          simp only [List.getLast?_cons_cons] at hlast
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil r rs)] at hlast ⊢
          simpa using hlast
        exact c64b_checkBlocks_card f hf (r :: rs) x_next s_hi x_end s_end (by omega) hcard_next (fun _ _ => trivial) hok hlast'
    · cases hok

private lemma c64b_chunk_0 :
    c56_oddPrimeCard (2 * 1102 - 1) ≤ 327 ∧
    ∀ n i j, 256 ≤ i → i < 2204 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 128 - 1) ≤ 53 := c60_oddPrimeCard_255
  have hok : c60_checkBlocks c56_cand79 [(130, 1, 54, 37, 4), (134, 2, 55, 37, 4), (138, 2, 57, 46, 5), (140, 1, 58, 28, 3), (142, 1, 60, 64, 7), (146, 2, 60, 37, 4), (150, 2, 61, 28, 3), (154, 2, 62, 19, 2), (158, 2, 64, 28, 3), (166, 3, 66, 47, 5), (174, 3, 68, 19, 2), (182, 3, 71, 19, 2), (190, 3, 74, 29, 3), (198, 3, 76, 29, 3), (206, 3, 79, 39, 4), (214, 3, 81, 10, 1), (222, 3, 85, 49, 5), (230, 3, 87, 10, 1), (238, 3, 90, 10, 1), (246, 3, 93, 10, 1), (254, 3, 95, 10, 1), (270, 4, 98, 41, 4), (286, 4, 104, 41, 4), (302, 4, 109, 31, 3), (318, 4, 114, 31, 3), (334, 4, 120, 21, 2), (350, 4, 124, 21, 2), (366, 4, 128, 32, 3), (382, 4, 134, 32, 3), (398, 4, 137, 11, 1), (414, 4, 143, 11, 1), (430, 4, 148, 11, 1), (462, 5, 156, 76, 7), (494, 5, 165, 11, 1), (526, 5, 176, 78, 7), (558, 5, 185, 45, 4), (590, 5, 192, 23, 2), (622, 5, 202, 23, 2), (654, 5, 213, 23, 2), (718, 6, 226, 23, 2), (782, 6, 245, 35, 3), (846, 6, 262, 47, 4), (910, 6, 279, 12, 1), (974, 6, 294, 12, 1), (1038, 6, 311, 37, 3), (1102, 6, 327, 25, 2)] 128 53 = some 1102 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 128 53 1102 327 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 128 53 1102 (by omega) hprev hok

private lemma c64b_chunk_1 :
    c56_oddPrimeCard (2 * 2062 - 1) ≤ 565 ∧
    ∀ n i j, 2204 ≤ i → i < 4124 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 1102 - 1) ≤ 327 := c64b_chunk_0.1
  have hok : c60_checkBlocks c56_cand79 [(1166, 6, 343, 25, 2), (1294, 7, 375, 62, 5), (1422, 7, 412, 25, 2), (1550, 7, 441, 38, 3), (1678, 7, 471, 13, 1), (1806, 7, 503, 13, 1), (1934, 7, 535, 13, 1), (2062, 7, 565, 27, 2)] 1102 327 = some 2062 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 1102 327 2062 565 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 1102 327 2062 (by omega) hprev hok

private lemma c64b_chunk_2 :
    c56_oddPrimeCard (2 * 3086 - 1) ≤ 802 ∧
    ∀ n i j, 4124 ≤ i → i < 6172 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 2062 - 1) ≤ 565 := c64b_chunk_1.1
  have hok : c60_checkBlocks c56_cand79 [(2318, 8, 623, 66, 5), (2574, 8, 685, 27, 2), (2830, 8, 745, 27, 2), (3086, 8, 802, 14, 1)] 2062 565 = some 3086 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 2062 565 3086 802 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 2062 565 3086 (by omega) hprev hok

private lemma c64b_chunk_3 :
    c56_oddPrimeCard (2 * 4110 - 1) ≤ 1033 ∧
    ∀ n i j, 6172 ≤ i → i < 8220 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 3086 - 1) ≤ 802 := c64b_chunk_2.1
  have hok : c60_checkBlocks c56_cand79 [(3342, 8, 860, 14, 1), (3598, 8, 919, 14, 1), (3854, 8, 979, 14, 1), (4110, 8, 1033, 29, 2)] 3086 802 = some 4110 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 3086 802 4110 1033 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 3086 802 4110 (by omega) hprev hok

private lemma c64b_chunk_4 :
    c56_oddPrimeCard (2 * 5134 - 1) ≤ 1277 ∧
    ∀ n i j, 8220 ≤ i → i < 10268 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 4110 - 1) ≤ 1033 := c64b_chunk_3.1
  have hok : c60_checkBlocks c56_cand79 [(4622, 9, 1156, 71, 5), (5134, 9, 1277, 43, 3)] 4110 1033 = some 5134 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 4110 1033 5134 1277 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 4110 1033 5134 (by omega) hprev hok

private lemma c64b_chunk_5 :
    c56_oddPrimeCard (2 * 6158 - 1) ≤ 1511 ∧
    ∀ n i j, 10268 ≤ i → i < 12316 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 5134 - 1) ≤ 1277 := c64b_chunk_4.1
  have hok : c60_checkBlocks c56_cand79 [(5646, 9, 1394, 29, 2), (6158, 9, 1511, 44, 3)] 5134 1277 = some 6158 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 5134 1277 6158 1511 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 5134 1277 6158 (by omega) hprev hok

private lemma c64b_chunk_6 :
    c56_oddPrimeCard (2 * 7182 - 1) ≤ 1752 ∧
    ∀ n i j, 12316 ≤ i → i < 14364 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 6158 - 1) ≤ 1511 := c64b_chunk_5.1
  have hok : c60_checkBlocks c56_cand79 [(6670, 9, 1638, 15, 1), (7182, 9, 1752, 15, 1)] 6158 1511 = some 7182 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 6158 1511 7182 1752 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 6158 1511 7182 (by omega) hprev hok

private lemma c64b_chunk_7 :
    c56_oddPrimeCard (2 * 8206 - 1) ≤ 2002 ∧
    ∀ n i j, 14364 ≤ i → i < 16412 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 7182 - 1) ≤ 1752 := c64b_chunk_6.1
  have hok : c60_checkBlocks c56_cand79 [(7694, 9, 1882, 15, 1), (8206, 9, 2002, 46, 3)] 7182 1752 = some 8206 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 7182 1752 8206 2002 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 7182 1752 8206 (by omega) hprev hok

private lemma c64b_chunk_8 :
    c56_oddPrimeCard (2 * 9230 - 1) ≤ 2251 ∧
    ∀ n i j, 16412 ≤ i → i < 18460 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 8206 - 1) ≤ 2002 := c64b_chunk_7.1
  have hok : c60_checkBlocks c56_cand79 [(8718, 9, 2123, 46, 3), (9230, 9, 2251, 46, 3)] 8206 2002 = some 9230 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 8206 2002 9230 2251 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 8206 2002 9230 (by omega) hprev hok

private lemma c64b_chunk_9 :
    c56_oddPrimeCard (2 * 10000 - 1) ≤ 2431 ∧
    ∀ n i j, 18460 ≤ i → i < 20000 → i < j → 2 * j ≤ n → n ≤ 2 * j + 1 →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hprev : c56_oddPrimeCard (2 * 9230 - 1) ≤ 2251 := c64b_chunk_8.1
  have hok : c60_checkBlocks c56_cand79 [(9742, 9, 2368, 31, 2), (9998, 8, 2430, 16, 1), (10000, 1, 2431, 16, 1)] 9230 2251 = some 10000 := rfl
  refine ⟨c64b_checkBlocks_card c56_cand79 c56_cand79_of_prime _ 9230 2251 10000 2431 (by omega) hprev (fun _ _ => trivial) hok rfl, ?_⟩
  exact c60_checkBlocks_sound c56_cand79 c56_cand79_of_prime _ 9230 2251 10000 (by omega) hprev hok

private lemma c64b_central_i256_19999 (n i j : ℕ)
    (hi1 : 256 ≤ i) (hi2 : i < 20000) (hij : i < j)
    (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  if h0 : i < 2204 then exact c64b_chunk_0.2 n i j (by omega) h0 hij hn_lo hn_hi else
  if h1 : i < 4124 then exact c64b_chunk_1.2 n i j (by omega) h1 hij hn_lo hn_hi else
  if h2 : i < 6172 then exact c64b_chunk_2.2 n i j (by omega) h2 hij hn_lo hn_hi else
  if h3 : i < 8220 then exact c64b_chunk_3.2 n i j (by omega) h3 hij hn_lo hn_hi else
  if h4 : i < 10268 then exact c64b_chunk_4.2 n i j (by omega) h4 hij hn_lo hn_hi else
  if h5 : i < 12316 then exact c64b_chunk_5.2 n i j (by omega) h5 hij hn_lo hn_hi else
  if h6 : i < 14364 then exact c64b_chunk_6.2 n i j (by omega) h6 hij hn_lo hn_hi else
  if h7 : i < 16412 then exact c64b_chunk_7.2 n i j (by omega) h7 hij hn_lo hn_hi else
  if h8 : i < 18460 then exact c64b_chunk_8.2 n i j (by omega) h8 hij hn_lo hn_hi else
  exact c64b_chunk_9.2 n i j (by omega) hi2 hij hn_lo hn_hi

private lemma c64b_erdos699_boundary_complete (n i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_cases hle2 : i ≤ 2
  · exact c59_erdos699_i_le_2 n i j hi hle2 hij (by omega)
  · by_cases hle5 : i ≤ 5
    · exact c50_toy_central_i345 n i j (by omega) hle5 hij hn_lo hn_hi
    · by_cases hle16 : i ≤ 16
      · exact c51_toy_central_i6_16 n i j (by omega) hle16 hij hn_lo hn_hi
      · by_cases hle30 : i ≤ 30
        · exact c53_central_i17_30 n i j (by omega) hle30 hij (by omega)
        · by_cases hle255 : i ≤ 255
          · exact c60_central_i31_255 n i j (by omega) hle255 hij hn_lo hn_hi
          · by_cases hlt20k : i < 20000
            · exact c64b_central_i256_19999 n i j (by omega) hlt20k hij hn_lo hn_hi
            · exact c51_erdos699_central_ge_20000 n i j (by omega) hij hn_lo hn_hi

private def c67_smoothLe (i x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (· ≤ i), p ^ x.factorization p

private def c67_roughGt (i x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (i < ·), p ^ x.factorization p

private lemma c67_smoothLe_pos (i x : ℕ) : 0 < c67_smoothLe i x := by
  unfold c67_smoothLe
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma c67_roughGt_pos (i x : ℕ) : 0 < c67_roughGt i x := by
  unfold c67_roughGt
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma c67_smoothLe_mul_roughGt (i x : ℕ) (hx : 0 < x) :
    c67_smoothLe i x * c67_roughGt i x = x := by
  unfold c67_smoothLe c67_roughGt
  have h1 : x.primeFactors.filter (i < ·) = x.primeFactors.filter (fun p => ¬ p ≤ i) := by
    ext p; simp [not_le]
  rw [h1, Finset.prod_filter_mul_prod_filter_not]
  have h2 := Nat.prod_factorization_pow_eq_self hx.ne'
  rwa [Finsupp.prod, Nat.support_factorization] at h2

private lemma c67_roughGt_dvd {i x : ℕ} (hx : 0 < x) : c67_roughGt i x ∣ x :=
  ⟨c67_smoothLe i x, by rw [mul_comm, c67_smoothLe_mul_roughGt i x hx]⟩

private lemma c67_prime_gt_of_dvd_roughGt {i x p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ c67_roughGt i x) : i < p := by
  unfold c67_roughGt at hd
  rw [hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨q, hq, hpd⟩ := hd
  rw [Finset.mem_filter] at hq
  have hqp : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq.1)).mp
      (hp.dvd_of_dvd_pow hpd)
  exact hqp ▸ hq.2

private lemma c67_prime_le_of_dvd_smoothLe {i x p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ c67_smoothLe i x) : p ≤ i := by
  unfold c67_smoothLe at hd
  rw [hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨q, hq, hpd⟩ := hd
  rw [Finset.mem_filter] at hq
  have hqp : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq.1)).mp
      (hp.dvd_of_dvd_pow hpd)
  exact hqp ▸ hq.2

private lemma c67_smoothLe_roughGt_unique {i x s r : ℕ} (hx : 0 < x) (hmul : s * r = x)
    (hs : ∀ p, Nat.Prime p → p ∣ s → p ≤ i)
    (hr : ∀ p, Nat.Prime p → p ∣ r → i < p) :
    s = c67_smoothLe i x ∧ r = c67_roughGt i x := by
  have hSR := c67_smoothLe_mul_roughGt i x hx
  have hcop1 : Nat.Coprime s (c67_roughGt i x) :=
    Nat.coprime_of_dvd fun p hp hps hpR =>
      absurd (hs p hp hps) (not_le.mpr (c67_prime_gt_of_dvd_roughGt hp hpR))
  have hcop2 : Nat.Coprime (c67_smoothLe i x) r :=
    Nat.coprime_of_dvd fun p hp hpS hpr =>
      absurd (c67_prime_le_of_dvd_smoothLe hp hpS) (not_le.mpr (hr p hp hpr))
  have hd1 : s ∣ c67_smoothLe i x := by
    have : s ∣ c67_smoothLe i x * c67_roughGt i x := ⟨r, by rw [hSR, hmul]⟩
    exact hcop1.dvd_of_dvd_mul_right this
  have hd2 : c67_smoothLe i x ∣ s := by
    have : c67_smoothLe i x ∣ s * r := ⟨c67_roughGt i x, by rw [hmul, hSR]⟩
    exact hcop2.dvd_of_dvd_mul_right this
  have hs_eq : s = c67_smoothLe i x := Nat.dvd_antisymm hd1 hd2
  have hr_eq : r = c67_roughGt i x := by
    apply Nat.eq_of_mul_eq_mul_left (c67_smoothLe_pos i x)
    calc c67_smoothLe i x * r = s * r := by rw [hs_eq]
      _ = x := hmul
      _ = c67_smoothLe i x * c67_roughGt i x := hSR.symm
  exact ⟨hs_eq, hr_eq⟩

private lemma c68_kummer_quot_not_dvd_choose {p n j : ℕ} (hp : Nat.Prime p) (hjn : j ≤ n)
    (hndvd : ¬ p ∣ n.choose j) :
    ∀ e, ¬ p ∣ (n / p ^ e).choose (j / p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  intro e
  induction e generalizing n j with
  | zero => simpa using hndvd
  | succ e ih =>
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := j)
    have hndvd_div : ¬ p ∣ (n / p).choose (j / p) := by
      intro hdvd
      apply hndvd
      have h0 : (n % p).choose (j % p) * (n / p).choose (j / p) ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd _)
      exact Nat.modEq_zero_iff_dvd.mp (hlucas.trans h0)
    have hstep := ih (Nat.div_le_div_right hjn) hndvd_div
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at hstep

private lemma c68_kummer_digit_le_of_not_dvd_choose {p n j : ℕ} (hp : Nat.Prime p) (hjn : j ≤ n)
    (hndvd : ¬ p ∣ n.choose j) (e : ℕ) :
    (j / p ^ e) % p ≤ (n / p ^ e) % p := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd_e := c68_kummer_quot_not_dvd_choose hp hjn hndvd e
  by_contra hlt
  have hgt : (n / p ^ e) % p < (j / p ^ e) % p := by omega
  have hzero : ((n / p ^ e) % p).choose ((j / p ^ e) % p) = 0 := Nat.choose_eq_zero_of_lt hgt
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := n / p ^ e) (k := j / p ^ e)
  rw [hzero, zero_mul] at hlucas
  exact hndvd_e (Nat.modEq_zero_iff_dvd.mp hlucas)

private lemma c70_kummer_base_p_digit_le {p n j : ℕ} (hp : Nat.Prime p) (hj : j ≤ n)
    (hndvd : ¬ p ∣ n.choose j) (k : ℕ) :
    ¬ p ∣ (n / p ^ k).choose (j / p ^ k) ∧ (j / p ^ k) % p ≤ (n / p ^ k) % p :=
  ⟨c68_kummer_quot_not_dvd_choose hp hj hndvd k,
   c68_kummer_digit_le_of_not_dvd_choose hp hj hndvd k⟩

private lemma c71_factor_smooth_rough_aux (i : ℕ) :
    ∀ x : ℕ, 0 < x → ∃ S R : ℕ, S * R = x ∧
      (∀ p, Nat.Prime p → p ∣ S → p ≤ i) ∧
      (∀ p, Nat.Prime p → p ∣ R → i < p) := by
  intro x
  refine Nat.strongRecOn x ?_
  intro n ih hn
  by_cases hex : ∃ p, Nat.Prime p ∧ p ≤ i ∧ p ∣ n
  · rcases hex with ⟨p, hp, hpi, ⟨y, rfl⟩⟩
    have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => by subst h; simp at hn)
    have hlt : y < p * y := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    obtain ⟨S, R, hSR, hS, hR⟩ := ih y hlt hy0
    refine ⟨p * S, R, ?_, ?_, hR⟩
    · calc p * S * R = p * (S * R) := by ring
        _ = p * y := by rw [hSR]
    · intro q hq hqmul
      rcases hq.dvd_mul.mp hqmul with hqp | hqS
      · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        omega
      · exact hS q hq hqS
  · refine ⟨1, n, one_mul n, ?_, ?_⟩
    · intro p hp hp1; exact absurd hp1 hp.not_dvd_one
    · intro p hp hpn
      by_contra hle
      exact hex ⟨p, hp, by omega, hpn⟩

private lemma c71_prime_gt_of_dvd_roughGt {i x p : ℕ} (hx : 0 < x)
    (hp : Nat.Prime p) (hdvd : p ∣ c67_roughGt i x) : i < p := by
  obtain ⟨S, R, hSR, hS, hR⟩ := c71_factor_smooth_rough_aux i x hx
  have huniq := c67_smoothLe_roughGt_unique hx hSR hS hR
  rw [← huniq.2] at hdvd
  exact hR p hp hdvd

private lemma c72_prime_le_of_dvd_smoothLe {i x p : ℕ} (hx : 0 < x) (hp : Nat.Prime p)
    (hdvd : p ∣ c67_smoothLe i x) : p ≤ i := by
  rcases c71_factor_smooth_rough_aux i x hx with ⟨S, R, hSR, hS, hR⟩
  have huniq := c67_smoothLe_roughGt_unique hx hSR hS hR
  rw [← huniq.1] at hdvd
  exact hS p hp hdvd

private lemma c72_sub_dvd_descFactorial (j i t : ℕ) (ht : t < i) : j - t ∣ j.descFactorial i := by
  induction i with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases htk : t = k
    · subst htk; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private lemma c72_roughGt_ppow_mod_le {n i j r p e : ℕ} (hi : 2 ≤ i) (hr : r < i)
    (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j))
    (hp : Nat.Prime p) (he : 0 < e) (hpe : p ^ e ∣ c67_roughGt i (n - r)) :
    i < p ∧ j % p ^ e ≤ r := by
  have hnr_pos : 0 < n - r := by omega
  have hp_dvd_R : p ∣ c67_roughGt i (n - r) := dvd_trans (dvd_pow_self p (by omega)) hpe
  have hpi : i < p := c71_prime_gt_of_dvd_roughGt hnr_pos hp hp_dvd_R
  have hR_dvd : c67_roughGt i (n - r) ∣ n - r :=
    ⟨c67_smoothLe i (n - r), by rw [mul_comm, c67_smoothLe_mul_roughGt i (n - r) hnr_pos]⟩
  have hpe_nr : p ^ e ∣ n - r := dvd_trans hpe hR_dvd
  have hp_nr : p ∣ n - r := dvd_trans (dvd_pow_self p (by omega)) hpe_nr
  have hp_desc : p ∣ n.descFactorial i := dvd_trans hp_nr (c72_sub_dvd_descFactorial n i r hr)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hp_desc
  have hndvd_fact : ¬ p ∣ i.factorial := hp.dvd_factorial.not.mpr (by omega)
  have hp_ni : p ∣ n.choose i := (hp.coprime_iff_not_dvd.mpr hndvd_fact).dvd_of_dvd_mul_left hp_desc
  have hndvd_nj : ¬ p ∣ n.choose j := by
    intro hp_nj
    exact hno p hp (by omega) (Nat.dvd_gcd hp_ni hp_nj)
  have hmod : j % p ^ e ≤ n % p ^ e :=
    c61_kummer_mod_le_of_not_dvd_choose n j p e hp (by omega) hndvd_nj
  rcases hpe_nr with ⟨k, hk⟩
  have hn_eq : n = p ^ e * k + r := by omega
  have hn_mod : n % p ^ e ≤ r := by
    rw [hn_eq, Nat.mul_add_mod]
    exact Nat.mod_le r (p ^ e)
  exact ⟨hpi, le_trans hmod hn_mod⟩

private lemma c72_roughGt_dvd_desc_succ {n i j r : ℕ} (hi : 2 ≤ i) (hr : r < i)
    (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j)) :
    c67_roughGt i (n - r) ∣ j.descFactorial (r + 1) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rcases c72_roughGt_ppow_mod_le hi hr hij hn hno hp he hpe with ⟨_, hmod⟩
    set t := j % p ^ e with ht_def
    have hpe_sub : p ^ e ∣ j - t := by
      refine ⟨j / p ^ e, ?_⟩
      have hdm := Nat.div_add_mod j (p ^ e)
      omega
    exact dvd_trans hpe_sub (c72_sub_dvd_descFactorial j (r + 1) t (by omega))

private lemma c73_erdos_smooth_index_subset_prod_dvd_fact (n i : ℕ) (hi : 2 ≤ i) (hn : i ≤ n)
    (A : Finset ℕ) (hA : A ⊆ Finset.range i) :
    ∃ U ⊆ A,
      A.card - ((Finset.range (i + 1)).filter Nat.Prime).card ≤ U.card ∧
      (∏ r ∈ U, c67_smoothLe i (n - r)) ∣ (i - 1).factorial := by
  classical
  let P := (Finset.range (i + 1)).filter Nat.Prime
  have hne : (Finset.range i).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let rmax : ℕ → ℕ := fun p =>
    Classical.choose (Finset.exists_max_image (Finset.range i) (fun r => (n - r).factorization p) hne)
  have hrmax_mem : ∀ p, rmax p ∈ Finset.range i := fun p =>
    (Classical.choose_spec (Finset.exists_max_image (Finset.range i) (fun r => (n - r).factorization p) hne)).1
  have hrmax_le : ∀ p r, r ∈ Finset.range i → (n - r).factorization p ≤ (n - rmax p).factorization p := fun p r hr =>
    (Classical.choose_spec (Finset.exists_max_image (Finset.range i) (fun r => (n - r).factorization p) hne)).2 r hr
  let U := A \ P.image rmax
  refine ⟨U, Finset.sdiff_subset, ?_, ?_⟩
  · have hsub : A ⊆ U ∪ P.image rmax := by
      intro x hx
      by_cases hxm : x ∈ P.image rmax
      · exact Finset.mem_union_right _ hxm
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxm⟩)
    have h1 : A.card ≤ U.card + (P.image rmax).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (P.image rmax).card ≤ P.card := Finset.card_image_le
    change A.card - P.card ≤ U.card
    omega
  · have hS_pos : ∀ r ∈ U, 0 < c67_smoothLe i (n - r) := by
      intro r hrU
      have hr : r < i := Finset.mem_range.mp (hA (Finset.sdiff_subset hrU))
      have hmul := c67_smoothLe_mul_roughGt i (n - r) (by omega)
      exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hmul; omega)
    have hprod_ne : (∏ r ∈ U, c67_smoothLe i (n - r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hrU => (hS_pos r hrU).ne')
    refine (Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_ne_zero (i - 1))).mp ?_
    intro p
    by_cases hp : Nat.Prime p
    · by_cases hpi : p ≤ i
      · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
        have hrm_notU : rmax p ∉ U := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem rmax hpP)
        have hrm_lt : rmax p < i := Finset.mem_range.mp (hrmax_mem p)
        rw [Nat.factorization_prod (fun r hrU => (hS_pos r hrU).ne')]
        simp only [Finsupp.finsetSum_apply]
        have hle_diff : ∀ r ∈ U,
            (c67_smoothLe i (n - r)).factorization p ≤
              (if r < rmax p then rmax p - r else r - rmax p).factorization p := by
          intro r hrU
          have hr : r < i := Finset.mem_range.mp (hA (Finset.sdiff_subset hrU))
          have hne_rm : r ≠ rmax p := fun heq => hrm_notU (heq ▸ hrU)
          have hSdvd : c67_smoothLe i (n - r) ∣ n - r :=
            ⟨c67_roughGt i (n - r), (c67_smoothLe_mul_roughGt i (n - r) (by omega)).symm⟩
          have hle1 : (c67_smoothLe i (n - r)).factorization p ≤ (n - r).factorization p :=
            ((Nat.factorization_le_iff_dvd (hS_pos r hrU).ne' (by omega)).mpr hSdvd) p
          set e := (n - r).factorization p
          have hpe1 : p ^ e ∣ n - r := Nat.ordProj_dvd (n - r) p
          have hpe2 : p ^ e ∣ n - rmax p :=
            (hp.pow_dvd_iff_le_factorization (by omega)).mpr (hrmax_le p r (Finset.mem_range.mpr hr))
          split_ifs with hlt
          · have hsub : n - r = (n - rmax p) + (rmax p - r) := by omega
            have hpe3 : p ^ e ∣ rmax p - r := (Nat.dvd_add_right hpe2).mp (hsub ▸ hpe1)
            exact hle1.trans ((hp.pow_dvd_iff_le_factorization (by omega)).mp hpe3)
          · have hsub : n - rmax p = (n - r) + (r - rmax p) := by omega
            have hpe3 : p ^ e ∣ r - rmax p := (Nat.dvd_add_right hpe1).mp (hsub ▸ hpe2)
            exact hle1.trans ((hp.pow_dvd_iff_le_factorization (by omega)).mp hpe3)
        let U1 := U.filter (· < rmax p)
        let U2 := U.filter (fun r => ¬ r < rmax p)
        have hdisj : Disjoint U1 U2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hunion : U = U1 ∪ U2 := by
          ext r
          simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
          tauto
        have hsplit : ∑ r ∈ U, (c67_smoothLe i (n - r)).factorization p ≤
            (∑ r ∈ U1, (rmax p - r).factorization p) + (∑ r ∈ U2, (r - rmax p).factorization p) := by
          calc ∑ r ∈ U, (c67_smoothLe i (n - r)).factorization p
              ≤ ∑ r ∈ U, (if r < rmax p then rmax p - r else r - rmax p).factorization p :=
                Finset.sum_le_sum hle_diff
            _ = (∑ r ∈ U1, (if r < rmax p then rmax p - r else r - rmax p).factorization p) +
                (∑ r ∈ U2, (if r < rmax p then rmax p - r else r - rmax p).factorization p) := by
                conv_lhs => rw [hunion]
                exact Finset.sum_union hdisj
            _ = (∑ r ∈ U1, (rmax p - r).factorization p) + (∑ r ∈ U2, (r - rmax p).factorization p) := by
                congr 1
                · exact Finset.sum_congr rfl (fun r hr => by
                    have hlt : r < rmax p := (Finset.mem_filter.mp hr).2
                    simp [hlt])
                · exact Finset.sum_congr rfl (fun r hr => by
                    have hnlt : ¬ r < rmax p := (Finset.mem_filter.mp hr).2
                    simp [hnlt])
        have hsum_Icc : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, k.factorization p = m.factorial.factorization p := by
          intro m
          have hprod_eq : ∏ k ∈ Finset.Icc 1 m, k = m.factorial := by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]
          rw [← hprod_eq, Nat.factorization_prod (fun k hk => by
            have := (Finset.mem_Icc.mp hk).1; omega)]
          simp only [Finsupp.finsetSum_apply]
        have hU1_le : ∑ r ∈ U1, (rmax p - r).factorization p ≤ (rmax p).factorial.factorization p := by
          rw [← hsum_Icc (rmax p)]
          have hinj : Set.InjOn (fun r => rmax p - r) (U1 : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' : a < rmax p := (Finset.mem_filter.mp ha).2
            have hb' : b < rmax p := (Finset.mem_filter.mp hb).2
            omega
          have h_img : ∑ k ∈ U1.image (fun r => rmax p - r), k.factorization p =
              ∑ r ∈ U1, (rmax p - r).factorization p :=
            Finset.sum_image (f := fun k => k.factorization p) hinj
          rw [← h_img]
          refine Finset.sum_le_sum_of_subset ?_
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          have hrlt : r < rmax p := (Finset.mem_filter.mp hr).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hU2_le : ∑ r ∈ U2, (r - rmax p).factorization p ≤ (i - 1 - rmax p).factorial.factorization p := by
          rw [← hsum_Icc (i - 1 - rmax p)]
          have hinj : Set.InjOn (fun r => r - rmax p) (U2 : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' : ¬ a < rmax p := (Finset.mem_filter.mp ha).2
            have hb' : ¬ b < rmax p := (Finset.mem_filter.mp hb).2
            omega
          have h_img : ∑ k ∈ U2.image (fun r => r - rmax p), k.factorization p =
              ∑ r ∈ U2, (r - rmax p).factorization p :=
            Finset.sum_image (f := fun k => k.factorization p) hinj
          rw [← h_img]
          refine Finset.sum_le_sum_of_subset ?_
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          have hrU := (Finset.mem_filter.mp hr).1
          have hrge : ¬ r < rmax p := (Finset.mem_filter.mp hr).2
          have hrlt : r < i := Finset.mem_range.mp (hA (Finset.sdiff_subset hrU))
          have hne_rm : r ≠ rmax p := fun heq => hrm_notU (heq ▸ hrU)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hfac_dvd : (rmax p).factorial * (i - 1 - rmax p).factorial ∣ (i - 1).factorial := by
          refine ⟨(i - 1).choose (rmax p), ?_⟩
          have hch := Nat.choose_mul_factorial_mul_factorial (show rmax p ≤ i - 1 by omega)
          linarith
        have hfac_le := ((Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _)).mpr hfac_dvd) p
        rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
            Finsupp.add_apply] at hfac_le
        omega
      · have hndvd : ¬ p ∣ ∏ r ∈ U, c67_smoothLe i (n - r) := by
          intro hdvd
          rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨r, hrU, hpr⟩
          have hr : r < i := Finset.mem_range.mp (hA (Finset.sdiff_subset hrU))
          have := c72_prime_le_of_dvd_smoothLe (by omega) hp hpr
          omega
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

private lemma c76_prod_dvd_of_pairwise_coprime {W : Finset ℕ} {f : ℕ → ℕ} {L : ℕ}
    (hcop : Set.Pairwise (W : Set ℕ) (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ r ∈ W, f r ∣ L) :
    (∏ r ∈ W, f r) ∣ L := by
  induction W using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have haL : f a ∣ L := hdvd a (Finset.mem_cons_self a s)
    have hsL : (∏ r ∈ s, f r) ∣ L :=
      ih (hcop.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_cons_of_mem hx)))
         (fun r hr => hdvd r (Finset.mem_cons_of_mem hr))
    have hcop_prod : Nat.Coprime (f a) (∏ r ∈ s, f r) :=
      Nat.Coprime.prod_right fun r hr =>
        hcop (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hr) (fun h => ha (h ▸ hr))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd haL hsL

private lemma c77_primorial_le_four_pow (M : ℕ) :
    (∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, p) ≤ 4 ^ M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM2 : M ≤ 2
    · interval_cases M
      · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.filter_empty,
          Finset.prod_empty, pow_zero, le_refl]
      · have h1 : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
        rw [h1, Finset.prod_empty]; norm_num
      · have h2 : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
        rw [h2, Finset.prod_singleton]; norm_num
    · by_cases heven : M % 2 = 0
      · have hnp : ¬ Nat.Prime M := by
          intro hp
          have h2 : 2 ∣ M := Nat.dvd_of_mod_eq_zero heven
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
        have heq : (Finset.Icc 1 M).filter Nat.Prime = (Finset.Icc 1 (M - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_cases hpe : p = M
            · exact False.elim (hnp (hpe ▸ hp))
            · omega
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        exact le_trans (ih (M - 1) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      · set m := M / 2
        have hM : M = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        have hunion : (Finset.Icc 1 M).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        rw [hunion, Finset.prod_union hdisj]
        have h1 : (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have h2_dvd : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
            (2 * m + 1).choose m := by
          apply c76_prod_dvd_of_pairwise_coprime
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
            exact (Nat.coprime_primes ha.2 hb.2).mpr hab
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
            have hfac : (2 * m + 1).choose m * m.factorial * (m + 1).factorial =
                (2 * m + 1).factorial := by
              have hsub : 2 * m + 1 - m = m + 1 := by omega
              rw [← hsub]
              exact Nat.choose_mul_factorial_mul_factorial (by omega)
            have hpdvd : p ∣ (2 * m + 1).choose m * m.factorial * (m + 1).factorial := by
              rw [hfac]
              exact Nat.dvd_factorial hp.2.pos hp.1.2
            have hnot1 : ¬ p ∣ (m + 1).factorial := by
              rw [hp.2.dvd_factorial]; omega
            have hnot2 : ¬ p ∣ m.factorial := by
              rw [hp.2.dvd_factorial]; omega
            rcases hp.2.dvd_mul.mp hpdvd with hcm | hfac1
            · rcases hp.2.dvd_mul.mp hcm with hc | hfac2
              · exact hc
              · exact False.elim (hnot2 hfac2)
            · exact False.elim (hnot1 hfac1)
        have h2_le_choose : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤
            (2 * m + 1).choose m :=
          Nat.le_of_dvd (Nat.choose_pos (by omega)) h2_dvd
        have hchoose_le : (2 * m + 1).choose m ≤ 4 ^ m := by
          have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            have hsub : 2 * m + 1 - m = m + 1 := by omega
            rwa [hsub] at this
          have hsub_fin : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
            omega
          have hsum_le : ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k ≤
              ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k :=
            Finset.sum_le_sum_of_subset hsub_fin
          rw [Finset.sum_pair (by omega : m ≠ m + 1), hsymm, Nat.sum_range_choose] at hsum_le
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ, pow_mul]
            ring
          rw [hpow] at hsum_le
          omega
        calc (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 (le_trans h2_le_choose hchoose_le)
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
          _ = 4 ^ M := by rw [← hM]

private lemma c80_prime_pow_in_Ioc_exp_unique (n i p e1 e2 : ℕ) (h2i : 2 * i ≤ n)
    (hp : Nat.Prime p)
    (hlo1 : n - i < p ^ e1) (hhi1 : p ^ e1 ≤ n)
    (hlo2 : n - i < p ^ e2) (hhi2 : p ^ e2 ≤ n) :
    e1 = e2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc : e1 + 1 ≤ e2 := hlt
    have hpow : p ^ (e1 + 1) ≤ p ^ e2 := Nat.pow_le_pow_right hp.pos hsucc
    have h2p : 2 ≤ p := hp.two_le
    have hmul : 2 * p ^ e1 ≤ p ^ (e1 + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ h2p
    omega
  · have hsucc : e2 + 1 ≤ e1 := hgt
    have hpow : p ^ (e2 + 1) ≤ p ^ e1 := Nat.pow_le_pow_right hp.pos hsucc
    have h2p : 2 ≤ p := hp.two_le
    have hmul : 2 * p ^ e2 ≤ p ^ (e2 + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ h2p
    omega

private lemma c80_exists_prime_in_Ioc_of_vonMangoldt_sum_gt (n i : ℕ) (h2i : 2 * i ≤ n)
    (hgt : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) <
      ∑ m ∈ Finset.Ioc (n - i) n, ArithmeticFunction.vonMangoldt m) :
    ∃ p, Nat.Prime p ∧ n - i < p ∧ p ≤ n := by
  by_contra hno
  have hno' : ∀ p, Nat.Prime p → n - i < p → ¬ p ≤ n :=
    fun p hp hlo hhi => hno ⟨p, hp, hlo, hhi⟩
  let S : Finset ℕ := (Finset.Ioc (n - i) n).filter IsPrimePow
  have hsum_eq : ∑ m ∈ Finset.Ioc (n - i) n, ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ S, ArithmeticFunction.vonMangoldt m := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hmS
    have hnot : ¬ IsPrimePow m := by
      intro hpp
      exact hmS (Finset.mem_filter.mpr ⟨hm, hpp⟩)
    rw [ArithmeticFunction.vonMangoldt_apply]
    simp only [hnot, ↓reduceIte]
  have hmin_pow : ∀ p k, Nat.Prime p → 0 < k → (p ^ k).minFac = p := by
    intro p k hp hk
    have h1lt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk)
    have hmf_prime : Nat.Prime (p ^ k).minFac := Nat.minFac_prime (by omega)
    have hmf_dvd_p : (p ^ k).minFac ∣ p := hmf_prime.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    exact (hp.eq_one_or_self_of_dvd _ hmf_dvd_p).resolve_left hmf_prime.ne_one
  have hmap : ∀ m ∈ S, m.minFac ∈ Finset.Icc 1 (Nat.sqrt n) := by
    intro m hm
    have hm_mem : m ∈ Finset.Ioc (n - i) n := (Finset.mem_filter.mp hm).1
    have hpp : IsPrimePow m := (Finset.mem_filter.mp hm).2
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
    rw [hmin_pow p k hp hk_pos]
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hm_mem
      exact hno' p hp (Finset.mem_Ioc.mp hm_mem).1 (Finset.mem_Ioc.mp hm_mem).2
    have hsq : p * p ≤ n := by
      have hpow : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      have hle : p ^ k ≤ n := (Finset.mem_Ioc.mp hm_mem).2
      rw [sq] at hpow
      exact le_trans hpow hle
    exact Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr hsq⟩
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    have hm1' := Finset.mem_filter.mp hm1
    have hm2' := Finset.mem_filter.mp hm2
    obtain ⟨p1, k1, hp1, hk1_pos, rfl⟩ := (isPrimePow_nat_iff m1).mp hm1'.2
    obtain ⟨p2, k2, hp2, hk2_pos, rfl⟩ := (isPrimePow_nat_iff m2).mp hm2'.2
    have hp_eq : p1 = p2 := by
      rw [← hmin_pow p1 k1 hp1 hk1_pos, ← hmin_pow p2 k2 hp2 hk2_pos]
      exact heq
    subst hp_eq
    have hk_eq : k1 = k2 := c80_prime_pow_in_Ioc_exp_unique n i p1 k1 k2 h2i hp1
      (Finset.mem_Ioc.mp hm1'.1).1 (Finset.mem_Ioc.mp hm1'.1).2
      (Finset.mem_Ioc.mp hm2'.1).1 (Finset.mem_Ioc.mp hm2'.1).2
    rw [hk_eq]
  have hcard : S.card ≤ Nat.sqrt n := by
    have hle := Finset.card_le_card_of_injOn Nat.minFac hmap hinj
    simpa only [Nat.card_Icc, add_tsub_cancel_right] using hle
  have hterm : ∀ m ∈ S, ArithmeticFunction.vonMangoldt m ≤ Real.log (n : ℝ) := by
    intro m hm
    have hm_mem := (Finset.mem_filter.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have h1 := (Finset.mem_Ioc.mp hm_mem).1
      exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm_mem).2
    exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hm_pos hm_le)
  have hbound : ∑ m ∈ S, ArithmeticFunction.vonMangoldt m ≤ (Nat.sqrt n : ℝ) * Real.log (n : ℝ) := by
    calc ∑ m ∈ S, ArithmeticFunction.vonMangoldt m
        ≤ ∑ _m ∈ S, Real.log (n : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.sqrt n : ℝ) * Real.log (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast hcard
        · apply Real.log_nonneg
          by_cases hn0 : n = 0
          · subst hn0
            have hS0 : S = ∅ := by
              ext x; simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
              intro h; omega
            exfalso
            rw [hsum_eq, hS0, Finset.sum_empty] at hgt
            simp only [Nat.sqrt_zero, Nat.cast_zero, zero_mul, lt_self_iff_false] at hgt
          · exact_mod_cast (by omega : 1 ≤ n)
  linarith

private lemma c80_erdos699_of_vonMangoldt_sum_gt (n i j : ℕ) (hij : i < j) (hn : 2 * j ≤ n)
    (hgt : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) <
      ∑ m ∈ Finset.Ioc (n - i) n, ArithmeticFunction.vonMangoldt m) :
    ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have h2i : 2 * i ≤ n := by omega
  obtain ⟨p, hp, hlo, hhi⟩ := c80_exists_prime_in_Ioc_of_vonMangoldt_sum_gt n i h2i hgt
  exact c59_erdos699_of_prime_in_Ioc n i j p hij hn hp hlo hhi

private lemma c80_sqrt_mul_log_lt_div (n c : ℕ) (hc : 1 ≤ c) (hn : (16 * c + 4) ^ 4 ≤ n) :
    (Nat.sqrt n : ℝ) * Real.log (n : ℝ) < (n : ℝ) / (2 * (c : ℝ)) := by
  let k := Nat.sqrt (Nat.sqrt n)
  have hk_ge : 16 * c + 4 ≤ k := by
    have h1 : (16 * c + 4) ^ 2 ≤ Nat.sqrt n := by
      apply Nat.le_sqrt.mpr
      have hpow : (16 * c + 4) ^ 2 * (16 * c + 4) ^ 2 = (16 * c + 4) ^ 4 := by ring
      rw [hpow]
      exact hn
    apply Nat.le_sqrt.mpr
    have hsq : (16 * c + 4) * (16 * c + 4) = (16 * c + 4) ^ 2 := by ring
    rw [hsq]
    exact h1
  have hk4_le : k ^ 4 ≤ n := by
    have h1 : k * k ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h3 : k ^ 4 = (k * k) * (k * k) := by ring
    rw [h3]
    exact le_trans (Nat.mul_le_mul h1 h1) h2
  have hsqrt_lt : Nat.sqrt n < (k + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (Nat.sqrt n)
    have hsq : (k + 1) ^ 2 = (k + 1) * (k + 1) := by ring
    rw [hsq]
    exact h
  have hn_lt : n < (k + 1) ^ 4 := by
    have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h2 : Nat.sqrt n + 1 ≤ (k + 1) ^ 2 := hsqrt_lt
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (k + 1) ^ 2 * (k + 1) ^ 2 :=
      Nat.mul_le_mul h2 h2
    have h4 : (k + 1) ^ 2 * (k + 1) ^ 2 = (k + 1) ^ 4 := by ring
    omega
  have hn_ge1 : 1 ≤ n := by
    have h1 : 1 ≤ (16 * c + 4) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog_le : Real.log (n : ℝ) ≤ 4 * ((k : ℝ) + 1) := by
    have hle_r : (n : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := by
      have hcast : ((k + 1 : ℕ) : ℝ) ^ 4 = ((k : ℝ) + 1) ^ 4 := by push_cast; rfl
      rw [← hcast]
      exact_mod_cast (Nat.le_of_lt hn_lt)
    have h1 : Real.log (n : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ 4) := Real.log_le_log hn_pos hle_r
    rw [Real.log_pow] at h1
    have h2 : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have hsub := Real.log_le_sub_one_of_pos hk1_pos
      linarith
    push_cast at h1
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_ge1)
  have hsqrt_le_r : (Nat.sqrt n : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have hcast : ((k + 1 : ℕ) : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast (Nat.le_of_lt hsqrt_lt)
  have hprod_le : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) ≤ 4 * ((k : ℝ) + 1) ^ 3 := by
    have hmul := mul_le_mul hsqrt_le_r hlog_le hlog_nn (by positivity)
    linarith
  have hnat_lt : 8 * c * (k + 1) ^ 3 < k ^ 4 := by
    have hcube : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hk4 : 4 ≤ k := by omega
      have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
      have h2 : (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) := by ring
      omega
    have hstep1 : 8 * c * (k + 1) ^ 3 ≤ 8 * c * (2 * k ^ 3) := Nat.mul_le_mul_left _ hcube
    have hstep2 : 8 * c * (2 * k ^ 3) = (16 * c) * k ^ 3 := by ring
    have hk3_pos : 0 < k ^ 3 := Nat.pow_pos (by omega)
    have hstep3 : (16 * c) * k ^ 3 < k * k ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) hk3_pos
    have hstep4 : k * k ^ 3 = k ^ 4 := by ring
    omega
  have hreal_lt : 4 * ((k : ℝ) + 1) ^ 3 * (2 * (c : ℝ)) < (n : ℝ) := by
    have h1 : 8 * c * (k + 1) ^ 3 < n := lt_of_lt_of_le hnat_lt hk4_le
    have h2 : ((8 * c * (k + 1) ^ 3 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have h2c_pos : (0 : ℝ) < 2 * (c : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    linarith
  rw [lt_div_iff₀ h2c_pos]
  have hmul2 : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) * (2 * (c : ℝ)) ≤
      4 * ((k : ℝ) + 1) ^ 3 * (2 * (c : ℝ)) :=
    mul_le_mul_of_nonneg_right hprod_le (le_of_lt h2c_pos)
  linarith

private lemma c80_erdos699_linear_of_psi_error (n i j c N0 : ℕ) (hc : 1 ≤ c)
    (_hi : 1 ≤ i) (hij : i < j) (hn : 2 * j ≤ n) (hci : n ≤ c * i)
    (hn_big : (16 * c + 4) ^ 4 ≤ n) (hni_ge : N0 ≤ n - i)
    (hpsi : ∀ m : ℕ, N0 ≤ m →
      |((∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ))| ≤
        (m : ℝ) / (4 * (c : ℝ))) :
    ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have hin : i ≤ n := by omega
  have hsum_split : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k =
      (∑ k ∈ Finset.Icc 1 (n - i), ArithmeticFunction.vonMangoldt k) +
      (∑ k ∈ Finset.Ioc (n - i) n, ArithmeticFunction.vonMangoldt k) := by
    have hunion : Finset.Icc 1 (n - i) ∪ Finset.Ioc (n - i) n = Finset.Icc 1 n := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n - i)) (Finset.Ioc (n - i) n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have h1 := (abs_le.mp (hpsi n (by omega))).1
  have h2 := (abs_le.mp (hpsi (n - i) hni_ge)).2
  have hcast_sub : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hin
  rw [hcast_sub] at h2
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hci_r : (n : ℝ) ≤ (c : ℝ) * (i : ℝ) := by exact_mod_cast hci
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.zero_le i)
  have h4c_pos : (0 : ℝ) < 4 * (c : ℝ) := by linarith
  have h2c_pos : (0 : ℝ) < 2 * (c : ℝ) := by linarith
  have hdiff_ge : (n : ℝ) / (2 * (c : ℝ)) ≤
      ∑ k ∈ Finset.Ioc (n - i) n, ArithmeticFunction.vonMangoldt k := by
    have h_ni : (n : ℝ) / (2 * (c : ℝ)) ≤ (i : ℝ) / 2 := by
      rw [div_le_div_iff₀ h2c_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h_err : (n : ℝ) / (4 * (c : ℝ)) + ((n : ℝ) - (i : ℝ)) / (4 * (c : ℝ)) ≤ (i : ℝ) / 2 := by
      rw [← add_div, div_le_div_iff₀ h4c_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hlt := c80_sqrt_mul_log_lt_div n c hc hn_big
  exact c80_erdos699_of_vonMangoldt_sum_gt n i j hij hn (lt_of_lt_of_le hlt hdiff_ge)

private lemma c80_log_sub_ge_half_log (n i : ℕ) (h2i : 2 * i ≤ n) (hn4 : 4 ≤ n) :
    Real.log (n : ℝ) / 2 ≤ Real.log ((n - i : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2ni : n ≤ 2 * (n - i) := by omega
  have hni_ge2 : 2 ≤ n - i := by omega
  have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - i)
  have hsq : n ≤ (n - i) * (n - i) := by
    have h1 : 2 * (n - i) ≤ (n - i) * (n - i) := Nat.mul_le_mul_right _ hni_ge2
    exact le_trans h2ni h1
  have hsq_r : (n : ℝ) ≤ ((n - i : ℕ) : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast hsq
  have hlog : Real.log (n : ℝ) ≤ Real.log (((n - i : ℕ) : ℝ) ^ 2) := Real.log_le_log hn_pos hsq_r
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma c80_erdos699_of_psi_error_at_endpoints (n i j : ℕ) (hij : i < j) (hn : 2 * j ≤ n)
    (herr : |(∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) - (n : ℝ)| +
      |(∑ k ∈ Finset.Icc 1 (n - i), ArithmeticFunction.vonMangoldt k) - ((n - i : ℕ) : ℝ)| +
      (Nat.sqrt n : ℝ) * Real.log (n : ℝ) < (i : ℝ)) :
    ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have hin : i ≤ n := by omega
  have hsum_split : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k =
      (∑ k ∈ Finset.Icc 1 (n - i), ArithmeticFunction.vonMangoldt k) +
      (∑ k ∈ Finset.Ioc (n - i) n, ArithmeticFunction.vonMangoldt k) := by
    have hunion : Finset.Icc 1 (n - i) ∪ Finset.Ioc (n - i) n = Finset.Icc 1 n := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n - i)) (Finset.Ioc (n - i) n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have h1 := (abs_le.mp (le_refl
    |(∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) - (n : ℝ)|)).1
  have h2 := (abs_le.mp (le_refl
    |(∑ k ∈ Finset.Icc 1 (n - i), ArithmeticFunction.vonMangoldt k) - ((n - i : ℕ) : ℝ)|)).2
  have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hin
  rw [hcast] at herr h2
  have hgt : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) <
      ∑ k ∈ Finset.Ioc (n - i) n, ArithmeticFunction.vonMangoldt k := by linarith
  exact c80_erdos699_of_vonMangoldt_sum_gt n i j hij hn hgt

private lemma c80_erdos699_of_psi_rel_error (n i j : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hij : i < j) (hn : 2 * j ≤ n)
    (h1 : |(∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) - (n : ℝ)| ≤ δ * (n : ℝ))
    (h2 : |(∑ k ∈ Finset.Icc 1 (n - i), ArithmeticFunction.vonMangoldt k) - ((n - i : ℕ) : ℝ)| ≤
      δ * ((n - i : ℕ) : ℝ))
    (hgap : 2 * δ * (n : ℝ) + (Nat.sqrt n : ℝ) * Real.log (n : ℝ) < (i : ℝ)) :
    ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have hle_ni : ((n - i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n i)
  have h2' : |(∑ k ∈ Finset.Icc 1 (n - i), ArithmeticFunction.vonMangoldt k) - ((n - i : ℕ) : ℝ)| ≤
      δ * (n : ℝ) := le_trans h2 (mul_le_mul_of_nonneg_left hle_ni hδ)
  exact c80_erdos699_of_psi_error_at_endpoints n i j hij hn (by linarith)

private lemma c80_erdos699_polylog_of_psi_error (n i j B N0 : ℕ) (hij : i < j) (hn : 2 * j ≤ n)
    (hn4 : 4 ≤ n) (hni_ge : N0 ≤ n - i)
    (hlog_ge : (2 : ℝ) ^ (B + 3) ≤ Real.log (n : ℝ))
    (hi_ge : (n : ℝ) / (Real.log (n : ℝ)) ^ B ≤ (i : ℝ))
    (hsqrt_lt : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) < (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ B))
    (hpsi : ∀ m : ℕ, N0 ≤ m →
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 1)) :
    ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have h2i : 2 * i ≤ n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (B + 3) := by positivity
    linarith
  have hlog_ni : Real.log (n : ℝ) / 2 ≤ Real.log ((n - i : ℕ) : ℝ) :=
    c80_log_sub_ge_half_log n i h2i hn4
  have hlog_ni_pos : 0 < Real.log ((n - i : ℕ) : ℝ) := by linarith
  have hpow_ni : (Real.log (n : ℝ)) ^ (B + 1) / (2 : ℝ) ^ (B + 1) ≤
      (Real.log ((n - i : ℕ) : ℝ)) ^ (B + 1) := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hlog_ni (B + 1)
  have hδ_pos : 0 < (2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1) := by positivity
  have hni_nn : (0 : ℝ) ≤ ((n - i : ℕ) : ℝ) := by positivity
  have h1 : |(∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) - (n : ℝ)| ≤
      ((2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1)) * (n : ℝ) := by
    have hp := hpsi n (by omega)
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (B + 1) := by
      exact_mod_cast (Nat.one_le_pow (B + 1) 2 (by omega))
    have hle : (n : ℝ) / (Real.log (n : ℝ)) ^ (B + 1) ≤
        ((2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1)) * (n : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    exact le_trans hp hle
  have h2 : |(∑ k ∈ Finset.Icc 1 (n - i), ArithmeticFunction.vonMangoldt k) - ((n - i : ℕ) : ℝ)| ≤
      ((2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1)) * ((n - i : ℕ) : ℝ) := by
    have hp := hpsi (n - i) hni_ge
    have hinv : (1 : ℝ) / (Real.log ((n - i : ℕ) : ℝ)) ^ (B + 1) ≤
        (2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hmul := mul_le_mul_of_nonneg_right hpow_ni (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (B + 1))
      have hcancel : (Real.log (n : ℝ)) ^ (B + 1) / (2 : ℝ) ^ (B + 1) * (2 : ℝ) ^ (B + 1) =
          (Real.log (n : ℝ)) ^ (B + 1) := div_mul_cancel₀ _ (by positivity)
      rw [hcancel] at hmul
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hinv hni_nn
    rw [one_div_mul_eq_div] at hmul2
    exact le_trans hp hmul2
  have h2δ_le : 2 * ((2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1)) * (n : ℝ) ≤
      (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ B) := by
    have hpow_split : (Real.log (n : ℝ)) ^ (B + 1) = (Real.log (n : ℝ)) ^ B * Real.log (n : ℝ) := by
      rw [pow_succ]
    have h2pow : (2 : ℝ) ^ (B + 3) = 4 * (2 : ℝ) ^ (B + 1) := by
      have : B + 3 = (B + 1) + 2 := by omega
      rw [this, pow_add]; norm_num; ring
    have hnum : 4 * (2 : ℝ) ^ (B + 1) ≤ Real.log (n : ℝ) := by linarith
    have hlhs : 2 * ((2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1)) * (n : ℝ) =
        (2 * (2 : ℝ) ^ (B + 1) * (n : ℝ)) / (Real.log (n : ℝ)) ^ (B + 1) := by ring
    rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity), hpow_split]
    have hfac : 2 * (2 : ℝ) ^ (B + 1) * (n : ℝ) * (2 * (Real.log (n : ℝ)) ^ B) =
        (4 * (2 : ℝ) ^ (B + 1)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ B) := by ring
    have hfac2 : (n : ℝ) * ((Real.log (n : ℝ)) ^ B * Real.log (n : ℝ)) =
        Real.log (n : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ B) := by ring
    rw [hfac, hfac2]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  have hgap : 2 * ((2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1)) * (n : ℝ) +
      (Nat.sqrt n : ℝ) * Real.log (n : ℝ) < (i : ℝ) := by
    have hsum_half : (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ B) +
        (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ B) = (n : ℝ) / (Real.log (n : ℝ)) ^ B := by
      have hne : (Real.log (n : ℝ)) ^ B ≠ 0 := ne_of_gt (by positivity)
      field_simp [hne]
      ring
    linarith
  exact c80_erdos699_of_psi_rel_error n i j
    ((2 : ℝ) ^ (B + 1) / (Real.log (n : ℝ)) ^ (B + 1)) (le_of_lt hδ_pos) hij hn h1 h2 hgap

private lemma c80_sqrt_mul_log_lt_div_polylog (n B : ℕ) (hn1 : 1 ≤ n)
    (hlog : (2 : ℝ) ^ (B + 3) * ((B + 2).factorial : ℝ) < Real.log (n : ℝ)) :
    (Nat.sqrt n : ℝ) * Real.log (n : ℝ) < (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ B) := by
  let y : ℝ := Real.log (n : ℝ) / 2
  have hfact_pos : (0 : ℝ) < ((B + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (B + 2)
  have hy_gt : (2 : ℝ) ^ (B + 2) * ((B + 2).factorial : ℝ) < y := by
    have h2 : (2 : ℝ) ^ (B + 3) * ((B + 2).factorial : ℝ) =
        2 * ((2 : ℝ) ^ (B + 2) * ((B + 2).factorial : ℝ)) := by
      rw [pow_succ']; ring
    rw [h2] at hlog
    dsimp only [y]
    linarith
  have hy_pos : 0 < y := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (B + 2) * ((B + 2).factorial : ℝ) := by positivity
    linarith
  have hlog_eq : Real.log (n : ℝ) = 2 * y := by dsimp only [y]; ring
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_sq : Real.exp y * Real.exp y = (n : ℝ) := by
    rw [← Real.exp_add]
    have hsum : y + y = Real.log (n : ℝ) := by dsimp only [y]; ring
    rw [hsum, Real.exp_log hn_pos]
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.exp y := by
    have hsq : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ Real.exp y * Real.exp y := by
      rw [hexp_sq]
      exact_mod_cast Nat.sqrt_le n
    nlinarith [Real.exp_pos y, (by positivity : (0 : ℝ) ≤ (Nat.sqrt n : ℝ))]
  have hexp_ge : y ^ (B + 2) / ((B + 2).factorial : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y (le_of_lt hy_pos) (B + 2)
  have hpoly_lt : 2 * (Real.log (n : ℝ)) ^ (B + 1) < Real.exp y := by
    have h1 : 2 * (Real.log (n : ℝ)) ^ (B + 1) * ((B + 2).factorial : ℝ) =
        ((2 : ℝ) ^ (B + 2) * ((B + 2).factorial : ℝ)) * y ^ (B + 1) := by
      rw [hlog_eq, mul_pow]
      have h2 : (2 : ℝ) ^ (B + 2) = 2 * (2 : ℝ) ^ (B + 1) := by rw [pow_succ']
      rw [h2]; ring
    have h2 : ((2 : ℝ) ^ (B + 2) * ((B + 2).factorial : ℝ)) * y ^ (B + 1) < y * y ^ (B + 1) :=
      mul_lt_mul_of_pos_right hy_gt (by positivity)
    have h3 : y * y ^ (B + 1) = y ^ (B + 2) := (pow_succ' y (B + 1)).symm
    have h4 : 2 * (Real.log (n : ℝ)) ^ (B + 1) < y ^ (B + 2) / ((B + 2).factorial : ℝ) := by
      rw [lt_div_iff₀ hfact_pos]
      linarith
    linarith
  have hsqrt_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
    have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (by omega : 0 < Nat.sqrt n)
  have hprod : (Nat.sqrt n : ℝ) * (2 * (Real.log (n : ℝ)) ^ (B + 1)) < (n : ℝ) := by
    have h1 : (Nat.sqrt n : ℝ) * (2 * (Real.log (n : ℝ)) ^ (B + 1)) <
        (Nat.sqrt n : ℝ) * Real.exp y := mul_lt_mul_of_pos_left hpoly_lt hsqrt_pos
    have h2 : (Nat.sqrt n : ℝ) * Real.exp y ≤ Real.exp y * Real.exp y :=
      mul_le_mul_of_nonneg_right hsqrt_le (le_of_lt (Real.exp_pos y))
    linarith
  rw [lt_div_iff₀ (by positivity)]
  have hrew : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) * (2 * (Real.log (n : ℝ)) ^ B) =
      (Nat.sqrt n : ℝ) * (2 * (Real.log (n : ℝ)) ^ (B + 1)) := by
    rw [pow_succ']; ring
  linarith

private lemma c80_erdos699_polylog_of_psi_error_explicit (n i j B N0 : ℕ) (hij : i < j) (hn : 2 * j ≤ n)
    (hn4 : 4 ≤ n) (hni_ge : N0 ≤ n - i)
    (hlog_ge : (2 : ℝ) ^ (B + 3) * ((B + 2).factorial : ℝ) < Real.log (n : ℝ))
    (hi_ge : (n : ℝ) / (Real.log (n : ℝ)) ^ B ≤ (i : ℝ))
    (hpsi : ∀ m : ℕ, N0 ≤ m →
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 1)) :
    ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have hfact1 : (1 : ℝ) ≤ ((B + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (B + 2)
  have hlog2 : (2 : ℝ) ^ (B + 3) ≤ Real.log (n : ℝ) := by
    have hmul : (2 : ℝ) ^ (B + 3) * 1 ≤ (2 : ℝ) ^ (B + 3) * ((B + 2).factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfact1 (by positivity)
    linarith
  have hsqrt_lt := c80_sqrt_mul_log_lt_div_polylog n B (by omega) hlog_ge
  exact c80_erdos699_polylog_of_psi_error n i j B N0 hij hn hn4 hni_ge hlog2 hi_ge hsqrt_lt hpsi

private lemma c80_erdos699_polylog_of_eventually_psi (B : ℕ)
    (hpsi : ∀ᶠ m : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 1)) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → i < j → 2 * j ≤ n →
      (n : ℝ) / (Real.log (n : ℝ)) ^ B ≤ (i : ℝ) →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hpsi
  let C : ℝ := (2 : ℝ) ^ (B + 3) * ((B + 2).factorial : ℝ)
  let M : ℕ := Nat.ceil (Real.exp C) + 1
  refine ⟨max (2 * N0 + 4) M, fun n i j hn hij h2j hi_ge => ?_⟩
  have hn4 : 4 ≤ n := le_trans (by omega : 4 ≤ 2 * N0 + 4) (le_trans (le_max_left _ _) hn)
  have h2N0 : 2 * N0 ≤ n := le_trans (by omega : 2 * N0 ≤ 2 * N0 + 4) (le_trans (le_max_left _ _) hn)
  have hni_ge : N0 ≤ n - i := by omega
  have hMn : M ≤ n := le_trans (le_max_right _ _) hn
  have hexp_lt : Real.exp C < (n : ℝ) := by
    have h1 : Real.exp C ≤ (Nat.ceil (Real.exp C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp C) : ℝ) < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    have h3 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
    linarith
  have hlog_ge : C < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos C) hexp_lt
    rwa [Real.log_exp] at h
  exact c80_erdos699_polylog_of_psi_error_explicit n i j B N0 hij h2j hn4 hni_ge hlog_ge hi_ge hN0

private lemma c80_erdos699_linear_of_eventually_psi (c : ℕ) (hc : 1 ≤ c)
    (hpsi : ∀ᶠ m : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        (m : ℝ) / (4 * (c : ℝ))) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → 1 ≤ i → i < j → 2 * j ≤ n → n ≤ c * i →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hpsi
  refine ⟨max (2 * N0) ((16 * c + 4) ^ 4), fun n i j hn hi hij h2j hci => ?_⟩
  have h2N0 : 2 * N0 ≤ n := le_trans (le_max_left _ _) hn
  have hbig : (16 * c + 4) ^ 4 ≤ n := le_trans (le_max_right _ _) hn
  exact c80_erdos699_linear_of_psi_error n i j c N0 hc hi hij h2j hci hbig (by omega) hN0

private lemma c82_eventually_inv_pow_of_const_inv_pow_succ (B : ℕ) (C : ℝ) (f : ℕ → ℝ)
    (hf : ∀ᶠ m : ℕ in Filter.atTop,
      |f m| ≤ C * (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 2)) :
    ∀ᶠ m : ℕ in Filter.atTop,
      |f m| ≤ (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 1) := by
  have hlog : ∀ᶠ m : ℕ in Filter.atTop, max C 1 ≤ Real.log (m : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max C 1)
  filter_upwards [hf, hlog] with m hm hlm
  have hC_le : C ≤ Real.log (m : ℝ) := le_trans (le_max_left C 1) hlm
  have hlog_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right C 1) hlm)
  have hpow_pos : 0 < (Real.log (m : ℝ)) ^ (B + 1) := pow_pos hlog_pos (B + 1)
  refine le_trans hm ?_
  rw [pow_succ, div_le_div_iff₀ (mul_pos hpow_pos hlog_pos) hpow_pos]
  calc
    C * (m : ℝ) * (Real.log (m : ℝ)) ^ (B + 1)
        ≤ Real.log (m : ℝ) * (m : ℝ) * (Real.log (m : ℝ)) ^ (B + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg m)) hpow_pos.le
    _ = (m : ℝ) * ((Real.log (m : ℝ)) ^ (B + 1) * Real.log (m : ℝ)) := by ring

private lemma c82_coprime_of_prime_gt_dvd_shifts (n i r₁ r₂ a b : ℕ)
    (hr₁ : r₁ < i) (hr₂ : r₂ < i) (hne : r₁ ≠ r₂) (hin : i ≤ n)
    (ha_dvd : a ∣ n - r₁) (hb_dvd : b ∣ n - r₂)
    (ha_gt : ∀ p, Nat.Prime p → p ∣ a → i < p) :
    Nat.Coprime a b := by
  by_contra hnc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_right a b)
  have hip : i < p := ha_gt p hp hpa
  have hp1 : p ∣ n - r₁ := dvd_trans hpa ha_dvd
  have hp2 : p ∣ n - r₂ := dvd_trans hpb hb_dvd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (n - r₁) - (n - r₂) = r₂ - r₁ := by omega
    have hpd : p ∣ r₂ - r₁ := by
      rw [← hsub]
      exact Nat.dvd_sub hp1 hp2
    have hle : p ≤ r₂ - r₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hpd
    omega
  · have hsub : (n - r₂) - (n - r₁) = r₁ - r₂ := by omega
    have hpd : p ∣ r₁ - r₂ := by
      rw [← hsub]
      exact Nat.dvd_sub hp2 hp1
    have hle : p ≤ r₁ - r₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hpd
    omega

private lemma c82_not_dvd_descFactorial_of_dvd_sub (j r s p : ℕ) (hp : Nat.Prime p)
    (hrs : r < s) (hsp : s < p) (hsj : s ≤ j) (hd : p ∣ j - s) :
    ¬ p ∣ j.descFactorial (r + 1) := by
  induction r with
  | zero =>
    rw [Nat.descFactorial_one]
    intro h0
    have hsub : j - (j - s) = s := by omega
    have hps : p ∣ s := by rw [← hsub]; exact Nat.dvd_sub h0 hd
    have hle : p ≤ s := Nat.le_of_dvd (by omega) hps
    omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    intro hmul
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · have hsub : (j - (k + 1)) - (j - s) = s - (k + 1) := by omega
      have hps : p ∣ s - (k + 1) := by rw [← hsub]; exact Nat.dvd_sub h1 hd
      have hle : p ≤ s - (k + 1) := Nat.le_of_dvd (by omega) hps
      omega
    · exact ih (by omega) h2

private lemma c82_prime_pow_dvd_single_of_dvd_descFactorial (j r p e : ℕ) (hp : Nat.Prime p)
    (hrp : r < p) (hd : p ^ e ∣ j.descFactorial (r + 1)) :
    ∃ t ≤ r, p ^ e ∣ j - t := by
  by_cases hj : r ≤ j
  · induction r with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      simpa [Nat.descFactorial_one] using hd
    | succ k ih =>
      rw [Nat.descFactorial_succ] at hd
      by_cases hp1 : p ∣ j - (k + 1)
      · have hnd : ¬ p ∣ j.descFactorial (k + 1) :=
          c82_not_dvd_descFactorial_of_dvd_sub j k (k + 1) p hp (Nat.lt_succ_self k) hrp hj hp1
        have hcop : Nat.Coprime (p ^ e) (j.descFactorial (k + 1)) :=
          (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
        exact ⟨k + 1, le_rfl, hcop.dvd_of_dvd_mul_right hd⟩
      · have hcop : Nat.Coprime (p ^ e) (j - (k + 1)) :=
          (hp.coprime_iff_not_dvd.mpr hp1).pow_left e
        obtain ⟨t, ht, hdt⟩ := ih (by omega) (hcop.dvd_of_dvd_mul_left hd) (by omega)
        exact ⟨t, by omega, hdt⟩
  · refine ⟨j, by omega, ?_⟩
    simp only [Nat.sub_self, dvd_zero]

private lemma c82_dvd_prod_of_prime_pow_dvd_mem {α : Type*} (S : Finset α) (g : α → ℕ) (m : ℕ)
    (h : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e → p ^ e ∣ m → ∃ a ∈ S, p ^ e ∣ g a) :
    m ∣ ∏ a ∈ S, g a := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero, one_dvd]
  · obtain ⟨a, ha, hda⟩ := h p e hp he hpe
    exact dvd_trans hda (Finset.dvd_prod_of_mem g ha)

private lemma c82_coprime_prod_right {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (m : ℕ)
    (h : ∀ b ∈ s, Nat.Coprime m (f b)) :
    Nat.Coprime m (∏ b ∈ s, f b) := by
  revert h
  induction s using Finset.induction with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    exact Nat.coprime_one_right m
  | @insert b t hbt ih =>
    intro h
    rw [Finset.prod_insert hbt]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma c82_prime_pow_dvd_mem_of_pairwise_coprime_prod {α : Type*} [DecidableEq α]
    (S : Finset α) (R : α → ℕ)
    (hcop : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (R a) (R b))
    (p e : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e)
    (hdvd : p ^ e ∣ ∏ a ∈ S, R a) :
    ∃ a ∈ S, p ^ e ∣ R a := by
  revert hcop hdvd
  induction S using Finset.induction with
  | empty =>
    intro _ hdvd
    rw [Finset.prod_empty] at hdvd
    have hp1 : p ∣ 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd
    exact absurd hp1 hp.not_dvd_one
  | @insert a s has ih =>
    intro hcop hdvd
    rw [Finset.prod_insert has] at hdvd
    by_cases hpa : p ∣ R a
    · have hcop_prod : Nat.Coprime p (∏ b ∈ s, R b) := by
        refine c82_coprime_prod_right s R p fun b hb => ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpb
        have hne : a ≠ b := fun h => has (h ▸ hb)
        have hca : Nat.Coprime (R a) (R b) :=
          hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hne
        have hpg : p ∣ Nat.gcd (R a) (R b) := Nat.dvd_gcd hpa hpb
        rw [hca.gcd_eq_one] at hpg
        exact hp.not_dvd_one hpg
      have hpe_cop : Nat.Coprime (p ^ e) (∏ b ∈ s, R b) := hcop_prod.pow_left e
      exact ⟨a, Finset.mem_insert_self a s, hpe_cop.dvd_of_dvd_mul_right hdvd⟩
    · have hpe_cop : Nat.Coprime (p ^ e) (R a) :=
        (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
      have hds : p ^ e ∣ ∏ b ∈ s, R b := hpe_cop.dvd_of_dvd_mul_left hdvd
      have hcop_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (R x) (R y) :=
        fun x hx y hy hxy =>
          hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      obtain ⟨b, hb, hdb⟩ := ih hcop_s hds
      exact ⟨b, Finset.mem_insert_of_mem hb, hdb⟩

private lemma c82_prod_dvd_prod_of_pairwise_coprime {α β : Type*} [DecidableEq α]
    (S : Finset α) (B : Finset β) (R : α → ℕ) (g : β → ℕ)
    (hcop : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (R a) (R b))
    (hmap : ∀ a ∈ S, ∀ p e : ℕ, Nat.Prime p → 1 ≤ e → p ^ e ∣ R a →
      ∃ z ∈ B, p ^ e ∣ g z) :
    (∏ a ∈ S, R a) ∣ ∏ z ∈ B, g z := by
  refine c82_dvd_prod_of_prime_pow_dvd_mem B g (∏ a ∈ S, R a) ?_
  intro p e hp he hdvd
  obtain ⟨a, ha, hda⟩ := c82_prime_pow_dvd_mem_of_pairwise_coprime_prod S R hcop p e hp he hdvd
  exact hmap a ha p e hp he hda

private lemma c82_farey_shift_mem_Icc_erase_zero (Δ : ℤ) (m k i r t : ℕ)
    (hmk : m < k) (hr : r < i) (htr : t ≤ r)
    (hmod : ((m : ℤ) * (r : ℤ) - Δ) % (k : ℤ) ≠ 0) :
    Δ + (k : ℤ) * (t : ℤ) - (m : ℤ) * (r : ℤ) ∈
      (Finset.Icc (Δ - (m : ℤ) * ((i - 1 : ℕ) : ℤ))
        (Δ + ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ))).erase 0 := by
  rw [Finset.mem_erase, Finset.mem_Icc]
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hdiv : (m : ℤ) * (r : ℤ) - Δ = (k : ℤ) * (t : ℤ) := by linarith
    rw [hdiv] at hmod
    exact hmod (Int.emod_eq_zero_of_dvd ⟨(t : ℤ), rfl⟩)
  · have hr_le : (r : ℤ) ≤ ((i - 1 : ℕ) : ℤ) := by omega
    have hmr : (m : ℤ) * (r : ℤ) ≤ (m : ℤ) * ((i - 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg m)
    have hkt : (0 : ℤ) ≤ (k : ℤ) * (t : ℤ) :=
      mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg t)
    linarith
  · have htr_z : (t : ℤ) ≤ (r : ℤ) := by exact_mod_cast htr
    have hr_le : (r : ℤ) ≤ ((i - 1 : ℕ) : ℤ) := by omega
    have hkm : ((k - m : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) := Nat.cast_sub (le_of_lt hmk)
    rw [hkm]
    have h1 : (k : ℤ) * (t : ℤ) ≤ (k : ℤ) * (r : ℤ) :=
      mul_le_mul_of_nonneg_left htr_z (Nat.cast_nonneg k)
    have h2 : ((k : ℤ) - (m : ℤ)) * (r : ℤ) ≤ ((k : ℤ) - (m : ℤ)) * ((i - 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hr_le (by omega)
    have hdist : ((k : ℤ) - (m : ℤ)) * (r : ℤ) = (k : ℤ) * (r : ℤ) - (m : ℤ) * (r : ℤ) := by ring
    linarith

private lemma c82_prime_pow_dvd_farey_shift_natAbs (n j m k r t p e : ℕ)
    (hrn : r ≤ n) (htj : t ≤ j)
    (hdn : p ^ e ∣ n - r) (hdj : p ^ e ∣ j - t) :
    p ^ e ∣ (((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)) +
      (k : ℤ) * (t : ℤ) - (m : ℤ) * (r : ℤ)).natAbs := by
  obtain ⟨q1, hq1⟩ := hdn
  obtain ⟨q2, hq2⟩ := hdj
  have h1 : (n : ℤ) - (r : ℤ) = ((p ^ e : ℕ) : ℤ) * (q1 : ℤ) := by
    have hsub : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub hrn
    rw [← hsub, hq1]
    push_cast
    rfl
  have h2 : (j : ℤ) - (t : ℤ) = ((p ^ e : ℕ) : ℤ) * (q2 : ℤ) := by
    have hsub : ((j - t : ℕ) : ℤ) = (j : ℤ) - (t : ℤ) := Nat.cast_sub htj
    rw [← hsub, hq2]
    push_cast
    rfl
  have hcomb :
      ((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)) + (k : ℤ) * (t : ℤ) - (m : ℤ) * (r : ℤ) =
        ((p ^ e : ℕ) : ℤ) * ((m : ℤ) * (q1 : ℤ) - (k : ℤ) * (q2 : ℤ)) := by
    calc
      ((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)) + (k : ℤ) * (t : ℤ) - (m : ℤ) * (r : ℤ)
          = (m : ℤ) * ((n : ℤ) - (r : ℤ)) - (k : ℤ) * ((j : ℤ) - (t : ℤ)) := by ring
      _ = (m : ℤ) * (((p ^ e : ℕ) : ℤ) * (q1 : ℤ)) -
            (k : ℤ) * (((p ^ e : ℕ) : ℤ) * (q2 : ℤ)) := by rw [h1, h2]
      _ = ((p ^ e : ℕ) : ℤ) * ((m : ℤ) * (q1 : ℤ) - (k : ℤ) * (q2 : ℤ)) := by ring
  refine ⟨((m : ℤ) * (q1 : ℤ) - (k : ℤ) * (q2 : ℤ)).natAbs, ?_⟩
  rw [hcomb, Int.natAbs_mul, Int.natAbs_natCast]

private lemma c82_farey_natAbs_le (Δ : ℤ) (m k i : ℕ) (hmk : m < k) (z : ℤ)
    (hz : z ∈ (Finset.Icc (Δ - (m : ℤ) * ((i - 1 : ℕ) : ℤ))
      (Δ + ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ))).erase 0) :
    z.natAbs ≤ Δ.natAbs + k * i := by
  rw [Finset.mem_erase, Finset.mem_Icc] at hz
  set B : ℕ := k * i
  have hmi : m * (i - 1) ≤ B := Nat.mul_le_mul (le_of_lt hmk) (Nat.sub_le i 1)
  have hkmi : (k - m) * (i - 1) ≤ B := Nat.mul_le_mul (Nat.sub_le k m) (Nat.sub_le i 1)
  have hmi_z : (m : ℤ) * ((i - 1 : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hmi
  have hkmi_z : ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hkmi
  have hlo : Δ - (B : ℤ) ≤ z := by linarith [hz.2.1, hmi_z]
  have hhi : z ≤ Δ + (B : ℤ) := by linarith [hz.2.2, hkmi_z]
  omega

private lemma c83_card_farey_nonzero_filter (Δ : ℤ) (m k i : ℕ) (hk : 1 ≤ k) (hcop : Nat.Coprime m k) :
    i - (i + k - 1) / k ≤
      ((Finset.range i).filter (fun r : ℕ => ((m : ℤ) * (r : ℤ) - Δ) % (k : ℤ) ≠ 0)).card := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.range i) (p := fun r : ℕ => ((m : ℤ) * (r : ℤ) - Δ) % (k : ℤ) ≠ 0)
  rw [Finset.card_range] at hsum
  have hzero :
      ((Finset.range i).filter (fun r : ℕ => ¬ ((m : ℤ) * (r : ℤ) - Δ) % (k : ℤ) ≠ 0)).card ≤
        (i + k - 1) / k := by
    calc ((Finset.range i).filter (fun r : ℕ => ¬ ((m : ℤ) * (r : ℤ) - Δ) % (k : ℤ) ≠ 0)).card
        ≤ (Finset.range ((i + k - 1) / k)).card := by
          refine Finset.card_le_card_of_injOn (fun r => r / k) ?_ ?_
          · intro r hr
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, not_not] at hr
            simp only [Finset.mem_coe, Finset.mem_range]
            have h1 : (r + k) / k ≤ (i + k - 1) / k := Nat.div_le_div_right (by omega)
            have h2 : (r + k) / k = r / k + 1 := Nat.add_div_right r (by omega)
            omega
          · intro r₁ hr₁ r₂ hr₂ hdiv
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, not_not] at hr₁ hr₂
            dsimp only at hdiv
            have hdvd_diff : ∀ a b : ℕ, a < b → a / k = b / k →
                ((m : ℤ) * (a : ℤ) - Δ) % (k : ℤ) = 0 →
                ((m : ℤ) * (b : ℤ) - Δ) % (k : ℤ) = 0 → False := by
              intro a b hab hq ha hb
              have hsub : (k : ℤ) ∣ ((m : ℤ) * (b : ℤ) - Δ) - ((m : ℤ) * (a : ℤ) - Δ) :=
                dvd_sub (Int.dvd_of_emod_eq_zero hb) (Int.dvd_of_emod_eq_zero ha)
              have hcast : ((m : ℤ) * (b : ℤ) - Δ) - ((m : ℤ) * (a : ℤ) - Δ) =
                  ((m * (b - a) : ℕ) : ℤ) := by
                rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hab)]
                ring
              rw [hcast] at hsub
              have hkdvd : k ∣ b - a := hcop.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp hsub)
              have hle : k ≤ b - a := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hkdvd
              have h1 : (a + k) / k ≤ b / k := Nat.div_le_div_right (by omega)
              have h2 : (a + k) / k = a / k + 1 := Nat.add_div_right a (by omega)
              omega
            rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
            · exact False.elim (hdvd_diff r₁ r₂ hlt hdiv hr₁.2 hr₂.2)
            · exact heq
            · exact False.elim (hdvd_diff r₂ r₁ hgt hdiv.symm hr₂.2 hr₁.2)
      _ = (i + k - 1) / k := Finset.card_range _
  omega

private lemma c83_card_odd_Icc_le (d i : ℕ) (hi : 1 ≤ i) :
    ((Finset.Icc ((d : ℤ) - ((i - 1 : ℕ) : ℤ)) ((d : ℤ) + ((i - 1 : ℕ) : ℤ))).filter
      (fun z => z % 2 ≠ 0)).card ≤ i := by
  calc ((Finset.Icc ((d : ℤ) - ((i - 1 : ℕ) : ℤ)) ((d : ℤ) + ((i - 1 : ℕ) : ℤ))).filter
        (fun z => z % 2 ≠ 0)).card
      ≤ (Finset.range i).card := by
        refine Finset.card_le_card_of_injOn
          (fun z => (z - ((d : ℤ) - ((i - 1 : ℕ) : ℤ))).toNat / 2) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz
          simp only [Finset.mem_coe, Finset.mem_range]
          omega
        · intro z₁ hz₁ z₂ hz₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
          dsimp only at hEq
          omega
    _ = i := Finset.card_range i

private lemma c83_prod_farey_natAbs_le (Δ : ℤ) (m k i : ℕ) (hi : 1 ≤ i) (hmk : m < k) :
    (∏ z ∈ (Finset.Icc (Δ - (m : ℤ) * ((i - 1 : ℕ) : ℤ))
      (Δ + ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ))).erase 0, z.natAbs) ≤
      (Δ.natAbs + k * i) ^ (k * i) := by
  set B0 := (Finset.Icc (Δ - (m : ℤ) * ((i - 1 : ℕ) : ℤ))
    (Δ + ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ))).erase 0
  have hcard : B0.card ≤ k * i := by
    have h1 : B0.card ≤ (Finset.Icc (Δ - (m : ℤ) * ((i - 1 : ℕ) : ℤ))
      (Δ + ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ))).card := Finset.card_erase_le
    rw [Int.card_Icc] at h1
    have hdiff : Δ + ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ) + 1 -
        (Δ - (m : ℤ) * ((i - 1 : ℕ) : ℤ)) = ((k * (i - 1) + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub (le_of_lt hmk)]
      ring
    rw [hdiff, Int.toNat_natCast] at h1
    have hle : k * (i - 1) + 1 ≤ k * i := by
      have hk1 : 1 ≤ k := by omega
      have hmul : k * (i - 1) + k = k * i := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hi]
      omega
    exact le_trans h1 hle
  have hprod : (∏ z ∈ B0, z.natAbs) ≤ ∏ _z ∈ B0, (Δ.natAbs + k * i) := by
    refine Finset.prod_le_prod ?_
    intro z hz
    exact c82_farey_natAbs_le Δ m k i hmk z hz
  rw [Finset.prod_const] at hprod
  have hbase : 1 ≤ Δ.natAbs + k * i := by
    have : 1 ≤ k * i := Nat.mul_pos (by omega) (by omega)
    omega
  exact le_trans hprod (Nat.pow_le_pow_right hbase hcard)

private lemma c83_prod_odd_Icc_natAbs_le (d i : ℕ) (hi : 1 ≤ i) :
    (∏ z ∈ (Finset.Icc ((d : ℤ) - ((i - 1 : ℕ) : ℤ)) ((d : ℤ) + ((i - 1 : ℕ) : ℤ))).filter
      (fun z => z % 2 ≠ 0), z.natAbs) ≤ (d + i) ^ i := by
  set B2 := (Finset.Icc ((d : ℤ) - ((i - 1 : ℕ) : ℤ)) ((d : ℤ) + ((i - 1 : ℕ) : ℤ))).filter
    (fun z => z % 2 ≠ 0)
  have hprod : (∏ z ∈ B2, z.natAbs) ≤ ∏ _z ∈ B2, (d + i) := by
    refine Finset.prod_le_prod ?_
    intro z hz
    simp only [B2, Finset.mem_filter, Finset.mem_Icc] at hz
    omega
  rw [Finset.prod_const] at hprod
  exact le_trans hprod (Nat.pow_le_pow_right (by omega) (c83_card_odd_Icc_le d i hi))

private lemma c83_erdos699_of_roughGt_prod_le (n i j E M : ℕ) (A : Finset ℕ)
    (hi : 2 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hA : A ⊆ Finset.range i)
    (hE : E ≤ A.card - ((Finset.range (i + 1)).filter Nat.Prime).card)
    (hR : (∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j)) →
      (∏ r ∈ A, c67_roughGt i (n - r)) ≤ M)
    (hM : (i - 1).factorial * M < (n - i + 1) ^ E) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  by_contra hcon
  have hno : ∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j) :=
    fun q hq hiq hd => hcon ⟨q, hq, hiq, hd⟩
  rcases c73_erdos_smooth_index_subset_prod_dvd_fact n i hi (by omega) A hA with
    ⟨U, hUA, hUcard, hSdvd⟩
  have hS : (∏ r ∈ U, c67_smoothLe i (n - r)) ≤ (i - 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) hSdvd
  have hRU_dvd : (∏ r ∈ U, c67_roughGt i (n - r)) ∣ (∏ r ∈ A, c67_roughGt i (n - r)) :=
    Finset.prod_dvd_prod_of_subset U A (fun r => c67_roughGt i (n - r)) hUA
  have hRA_pos : 0 < ∏ r ∈ A, c67_roughGt i (n - r) :=
    Finset.prod_pos (fun r _ => c67_roughGt_pos i (n - r))
  have hRU : (∏ r ∈ U, c67_roughGt i (n - r)) ≤ M :=
    le_trans (Nat.le_of_dvd hRA_pos hRU_dvd) (hR hno)
  have hprod_eq :
      (∏ r ∈ U, c67_smoothLe i (n - r)) * (∏ r ∈ U, c67_roughGt i (n - r)) =
        ∏ r ∈ U, (n - r) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro r hr
    have hri : r < i := Finset.mem_range.mp (hA (hUA hr))
    exact c67_smoothLe_mul_roughGt i (n - r) (by omega)
  have hlow : (n - i + 1) ^ U.card ≤ ∏ r ∈ U, (n - r) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod ?_
    intro r hr
    have hri : r < i := Finset.mem_range.mp (hA (hUA hr))
    omega
  have hpow : (n - i + 1) ^ E ≤ (n - i + 1) ^ U.card :=
    Nat.pow_le_pow_right (by omega) (le_trans hE hUcard)
  have hmul : ∏ r ∈ U, (n - r) ≤ (i - 1).factorial * M := by
    rw [← hprod_eq]
    exact Nat.mul_le_mul hS hRU
  exact absurd hM (not_lt.mpr (le_trans hpow (le_trans hlow hmul)))

private lemma c83_farey_shift_mem_odd_Icc (d i r t : ℕ) (hr : r < i) (htr : t ≤ r)
    (hmod : ((r : ℤ) - (d : ℤ)) % 2 ≠ 0) :
    (d : ℤ) + 2 * (t : ℤ) - (r : ℤ) ∈
      (Finset.Icc ((d : ℤ) - ((i - 1 : ℕ) : ℤ)) ((d : ℤ) + ((i - 1 : ℕ) : ℤ))).filter
        (fun z => z % 2 ≠ 0) := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma c83_roughGt_prod_dvd_of_farey_map (n i j m k : ℕ) (A : Finset ℕ) (B : Finset ℤ)
    (hi : 2 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hA : A ⊆ Finset.range i)
    (hno : ∀ q, Nat.Prime q → i ≤ q → ¬ q ∣ (n.choose i).gcd (n.choose j))
    (hB : ∀ r ∈ A, ∀ t ≤ r,
      ((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)) + (k : ℤ) * (t : ℤ) - (m : ℤ) * (r : ℤ) ∈ B) :
    (∏ r ∈ A, c67_roughGt i (n - r)) ∣ ∏ z ∈ B, z.natAbs := by
  refine c82_prod_dvd_prod_of_pairwise_coprime A B (fun r => c67_roughGt i (n - r)) Int.natAbs ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ hne
    have h1 : r₁ < i := Finset.mem_range.mp (hA hr₁)
    have h2 : r₂ < i := Finset.mem_range.mp (hA hr₂)
    exact c82_coprime_of_prime_gt_dvd_shifts n i r₁ r₂ _ _ h1 h2 hne (by omega)
      (c67_roughGt_dvd (by omega)) (c67_roughGt_dvd (by omega))
      (fun p hp hd => c67_prime_gt_of_dvd_roughGt hp hd)
  · intro r hr p e hp he hd
    have hri : r < i := Finset.mem_range.mp (hA hr)
    have hp_dvd : p ∣ c67_roughGt i (n - r) := dvd_trans (dvd_pow_self p (by omega)) hd
    have hip : i < p := c67_prime_gt_of_dvd_roughGt hp hp_dvd
    have hdesc : p ^ e ∣ j.descFactorial (r + 1) :=
      dvd_trans hd (c72_roughGt_dvd_desc_succ hi hri hij hn hno)
    rcases c82_prime_pow_dvd_single_of_dvd_descFactorial j r p e hp (by omega) hdesc with
      ⟨t, htr, hjt⟩
    refine ⟨((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)) + (k : ℤ) * (t : ℤ) - (m : ℤ) * (r : ℤ),
      hB r hr t htr, ?_⟩
    exact c82_prime_pow_dvd_farey_shift_natAbs n j m k r t p e (by omega) (by omega)
      (dvd_trans hd (c67_roughGt_dvd (by omega))) hjt

private lemma c83_toy_near_central_sqrt_band (n i j : ℕ)
    (hi : 2 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hbd : (i - 1).factorial * (n - 2 * j + i) ^ i <
      (n - i + 1) ^ (i / 2 - ((Finset.range (i + 1)).filter Nat.Prime).card)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  set d : ℕ := n - 2 * j
  set A2 := (Finset.range i).filter (fun r : ℕ => ((1 : ℤ) * (r : ℤ) - (d : ℤ)) % (2 : ℤ) ≠ 0)
  set B2 := (Finset.Icc ((d : ℤ) - ((i - 1 : ℕ) : ℤ)) ((d : ℤ) + ((i - 1 : ℕ) : ℤ))).filter
    (fun z => z % 2 ≠ 0)
  refine c83_erdos699_of_roughGt_prod_le n i j
    (i / 2 - ((Finset.range (i + 1)).filter Nat.Prime).card) ((d + i) ^ i) A2 hi hij hn
    (Finset.filter_subset _ _) ?_ ?_ hbd
  · have hA2 := c83_card_farey_nonzero_filter (d : ℤ) 1 2 i (by omega) (by decide)
    change i - (i + 2 - 1) / 2 ≤ A2.card at hA2
    exact Nat.sub_le_sub_right (by omega : i / 2 ≤ A2.card) _
  · intro hno
    have hdvd : (∏ r ∈ A2, c67_roughGt i (n - r)) ∣ ∏ z ∈ B2, z.natAbs := by
      refine c83_roughGt_prod_dvd_of_farey_map n i j 1 2 A2 B2 hi hij hn
        (Finset.filter_subset _ _) hno ?_
      intro r hr t htr
      simp only [A2, Finset.mem_filter, Finset.mem_range] at hr
      have hd_eq : ((1 : ℕ) : ℤ) * (n : ℤ) - ((2 : ℕ) : ℤ) * (j : ℤ) +
          ((2 : ℕ) : ℤ) * (t : ℤ) - ((1 : ℕ) : ℤ) * (r : ℤ) =
          (d : ℤ) + 2 * (t : ℤ) - (r : ℤ) := by
        simp only [Nat.cast_one, Nat.cast_ofNat, d]; omega
      rw [hd_eq]
      exact c83_farey_shift_mem_odd_Icc d i r t hr.1 htr (by omega)
    have hB2_pos : 0 < ∏ z ∈ B2, z.natAbs :=
      Finset.prod_pos (fun z hz => Int.natAbs_pos.mpr (by
        simp only [B2, Finset.mem_filter] at hz; omega))
    exact le_trans (Nat.le_of_dvd hB2_pos hdvd) (c83_prod_odd_Icc_natAbs_le d i (by omega))

private lemma c83_interior_farey_value_collapse (n i j m k : ℕ)
    (hi : 2 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hmk : m < k) (hcop : Nat.Coprime m k)
    (hbd : (i - 1).factorial * (((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)).natAbs + k * i) ^ (k * i) <
      (n - i + 1) ^ (i - (i + k - 1) / k - ((Finset.range (i + 1)).filter Nat.Prime).card)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  set Δ : ℤ := (m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)
  set A := (Finset.range i).filter (fun r : ℕ => ((m : ℤ) * (r : ℤ) - Δ) % (k : ℤ) ≠ 0)
  set B0 := (Finset.Icc (Δ - (m : ℤ) * ((i - 1 : ℕ) : ℤ))
    (Δ + ((k - m : ℕ) : ℤ) * ((i - 1 : ℕ) : ℤ))).erase 0
  refine c83_erdos699_of_roughGt_prod_le n i j
    (i - (i + k - 1) / k - ((Finset.range (i + 1)).filter Nat.Prime).card)
    ((Δ.natAbs + k * i) ^ (k * i)) A hi hij hn (Finset.filter_subset _ _) ?_ ?_ hbd
  · exact Nat.sub_le_sub_right (c83_card_farey_nonzero_filter Δ m k i (by omega) hcop) _
  · intro hno
    have hdvd : (∏ r ∈ A, c67_roughGt i (n - r)) ∣ ∏ z ∈ B0, z.natAbs := by
      refine c83_roughGt_prod_dvd_of_farey_map n i j m k A B0 hi hij hn
        (Finset.filter_subset _ _) hno ?_
      intro r hr t htr
      simp only [A, Finset.mem_filter, Finset.mem_range] at hr
      exact c82_farey_shift_mem_Icc_erase_zero Δ m k i r t hmk hr.1 htr hr.2
    have hB0_pos : 0 < ∏ z ∈ B0, z.natAbs :=
      Finset.prod_pos (fun z hz => Int.natAbs_pos.mpr (Finset.mem_erase.mp hz).1)
    exact le_trans (Nat.le_of_dvd hB0_pos hdvd) (c83_prod_farey_natAbs_le Δ m k i (by omega) hmk)

private lemma c83_ceil_div_le_half (i k : ℕ) (hk : 2 ≤ k) :
    (i + k - 1) / k ≤ (i + 1) / 2 := by
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k), Nat.succ_eq_add_one]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [zero_add]
    omega
  · have h2 : i ≤ 2 * ((i + 1) / 2) := by omega
    have hmul : 2 * ((i + 1) / 2) ≤ k * ((i + 1) / 2) := Nat.mul_le_mul_right _ hk
    have hcomm : ((i + 1) / 2 + 1) * k = k * ((i + 1) / 2) + k := by ring
    omega

private lemma c84_prime_count_le_div_three_add_two (i : ℕ) :
    ((Finset.range (i + 1)).filter Nat.Prime).card ≤ i / 3 + 2 := by
  induction i using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 8
    · interval_cases n <;> decide
    · have hih := ih (n - 6) (by omega)
      have hsplit : (Finset.range (n + 1)).filter Nat.Prime ⊆
          ((Finset.range (n - 6 + 1)).filter Nat.Prime) ∪
          ((Finset.Icc (n - 5) n).filter Nat.Prime) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc] at hp ⊢
        by_cases hlt : p < n - 6 + 1
        · exact Or.inl ⟨hlt, hp.2⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp.2⟩
      have hcard_block : ((Finset.Icc (n - 5) n).filter Nat.Prime).card ≤ 2 := by
        have hmaps : Set.MapsTo (fun x => x % 6) (((Finset.Icc (n - 5) n).filter Nat.Prime) : Set ℕ)
            (({1, 5} : Finset ℕ) : Set ℕ) := by
          intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hp ⊢
          have hm2 : p % 2 ≠ 0 := by
            intro h
            rcases hp.2.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
          have hm3 : p % 3 ≠ 0 := by
            intro h
            rcases hp.2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
          omega
        have hinj : Set.InjOn (fun x => x % 6) (((Finset.Icc (n - 5) n).filter Nat.Prime) : Set ℕ) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
          dsimp only at hab
          omega
        have hle := Finset.card_le_card_of_injOn (fun x => x % 6) hmaps hinj
        have h2card : ({1, 5} : Finset ℕ).card = 2 := by decide
        omega
      have hle1 : ((Finset.range (n + 1)).filter Nat.Prime).card ≤
          ((Finset.range (n - 6 + 1)).filter Nat.Prime).card +
          ((Finset.Icc (n - 5) n).filter Nat.Prime).card :=
        (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      omega

private lemma c84_div_twelve_le_half_exp (i : ℕ) (hi : 24 ≤ i) :
    i / 12 ≤ i / 2 - ((Finset.range (i + 1)).filter Nat.Prime).card := by
  have hpi := c84_prime_count_le_div_three_add_two i
  omega

private lemma c84_factorial_pred_le_pow (i : ℕ) : (i - 1).factorial ≤ i ^ i := by
  have hle : ∀ m : ℕ, m.factorial ≤ m ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (k + 1)
        (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
  rcases i with _ | m
  · decide
  · simpa only [Nat.add_sub_cancel] using
      (hle m).trans ((Nat.pow_le_pow_left (Nat.le_succ m) m).trans
        (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ m)))

private lemma c84_erdos699_near_central_explicit (n i j : ℕ)
    (hi : 24 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hbd : (n - 2 * j + i) ^ 36 < n - i + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  set B := n - 2 * j + i
  have hfact : (i - 1).factorial ≤ B ^ i :=
    (c84_factorial_pred_le_pow i).trans (Nat.pow_le_pow_left (by omega) i)
  have hmul : (i - 1).factorial * B ^ i ≤ B ^ (2 * i) := by
    calc (i - 1).factorial * B ^ i
        ≤ B ^ i * B ^ i := Nat.mul_le_mul_right _ hfact
      _ = B ^ (i + i) := (pow_add _ _ _).symm
      _ = B ^ (2 * i) := by congr 1; omega
  have hlhs : B ^ (2 * i) ≤ (B ^ 36) ^ (i / 12) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : (B ^ 36) ^ (i / 12) < (n - i + 1) ^ (i / 12) :=
    Nat.pow_lt_pow_left hbd (by omega)
  have hrhs : (n - i + 1) ^ (i / 12) ≤
      (n - i + 1) ^ (i / 2 - ((Finset.range (i + 1)).filter Nat.Prime).card) :=
    Nat.pow_le_pow_right (by omega) (c84_div_twelve_le_half_exp i hi)
  exact c83_toy_near_central_sqrt_band n i j (by omega) hij hn
    (lt_of_le_of_lt (hmul.trans hlhs) (lt_of_lt_of_le hlt hrhs))

private lemma c84_erdos699_farey_explicit (n i j m k : ℕ)
    (hi : 24 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hk : 2 ≤ k) (hmk : m < k) (hcop : Nat.Coprime m k)
    (hbd : (((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)).natAbs + k * i) ^ (18 * (k + 1)) < n - i + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  set B := ((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)).natAbs + k * i
  have hiB : i ≤ B :=
    le_trans (Nat.le_mul_of_pos_left i (by omega : 0 < k)) (Nat.le_add_left _ _)
  have hB_pos : 0 < B := by omega
  have hfact : (i - 1).factorial ≤ B ^ i :=
    (c84_factorial_pred_le_pow i).trans (Nat.pow_le_pow_left hiB i)
  have hmul : (i - 1).factorial * B ^ (k * i) ≤ B ^ ((k + 1) * i) := by
    calc (i - 1).factorial * B ^ (k * i)
        ≤ B ^ i * B ^ (k * i) := Nat.mul_le_mul_right _ hfact
      _ = B ^ (i + k * i) := (pow_add _ _ _).symm
      _ = B ^ ((k + 1) * i) := by congr 1; ring
  have hexp_le : (k + 1) * i ≤ 18 * (k + 1) * (i / 12) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm] using
      Nat.mul_le_mul_left (k + 1) (by omega : i ≤ 18 * (i / 12))
  have hlhs : B ^ ((k + 1) * i) ≤ (B ^ (18 * (k + 1))) ^ (i / 12) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hB_pos hexp_le
  have hlt : (B ^ (18 * (k + 1))) ^ (i / 12) < (n - i + 1) ^ (i / 12) :=
    Nat.pow_lt_pow_left hbd (by omega)
  have hceil : (i + k - 1) / k ≤ (i + 1) / 2 := c83_ceil_div_le_half i k hk
  have hE : i / 12 ≤ i - (i + k - 1) / k - ((Finset.range (i + 1)).filter Nat.Prime).card := by
    have := c84_div_twelve_le_half_exp i hi; omega
  have hrhs : (n - i + 1) ^ (i / 12) ≤
      (n - i + 1) ^ (i - (i + k - 1) / k - ((Finset.range (i + 1)).filter Nat.Prime).card) :=
    Nat.pow_le_pow_right (by omega) hE
  exact c83_interior_farey_value_collapse n i j m k (by omega) hij hn hmk hcop
    (lt_of_le_of_lt (hmul.trans hlhs) (lt_of_lt_of_le hlt hrhs))

private theorem c84_erdos699_interior_large_i (c : ℕ) (hc : 1 ≤ c) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → 1 ≤ i → i < j → 2 * j ≤ n → n ≤ c * i →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have hε : (0 : ℝ) < 1 / (4 * (c : ℝ)) := by positivity
  have hpsi : ∀ᶠ m : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        (m : ℝ) / (4 * (c : ℝ)) := by
    filter_upwards [WienerPnt.eventually_psi_abs_sub_le (1 / (4 * (c : ℝ))) hε] with m hm
    simpa only [one_div, inv_mul_eq_div] using hm
  exact c80_erdos699_linear_of_eventually_psi c hc hpsi

private lemma c85_erdos699_of_j_pow_le_n_pow_of_pi_le (n i j a b B : ℕ)
    (hi : 2 ≤ i) (hij : i < j) (hjn : j < n) (hb : 1 ≤ b)
    (hpi : ((Finset.range i).filter Nat.Prime).card ≤ B)
    (hexp : a * i ≤ b * (i - B)) (hpow_ab : j ^ b ≤ n ^ a) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hpi_le : i - B ≤ i - ((Finset.range i).filter Nat.Prime).card := by omega
  have hpow_b : (j ^ i) ^ b ≤ (n ^ (i - ((Finset.range i).filter Nat.Prime).card)) ^ b := by
    calc (j ^ i) ^ b = (j ^ b) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (n ^ a) ^ i := Nat.pow_le_pow_left hpow_ab i
      _ = n ^ (a * i) := by rw [← pow_mul]
      _ ≤ n ^ (b * (i - B)) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ n ^ (b * (i - ((Finset.range i).filter Nat.Prime).card)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left b hpi_le)
      _ = (n ^ (i - ((Finset.range i).filter Nat.Prime).card)) ^ b := by
          rw [← pow_mul, mul_comm]
  have hge : j ^ i ≤ n ^ (i - ((Finset.range i).filter Nat.Prime).card) :=
    le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) hpow_b
  exact c59_erdos699_of_smooth_power_ge n i j hi hij hjn hge

private lemma c86_half_log_mul_prime_count_le (i : ℕ) (hi : 1 ≤ i) :
    (Nat.log 2 i / 2) * ((Finset.range i).filter Nat.Prime).card ≤ 3 * i := by
  set m := Nat.log 2 i / 2
  set S := (Finset.range i).filter Nat.Prime
  set Slo := S.filter (fun p => p < 2 ^ m)
  set Shi := S.filter (fun p => 2 ^ m ≤ p)
  have hunion : S = Slo ∪ Shi := by
    ext p
    simp only [Slo, Shi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_ge p (2 ^ m) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slo, Shi, Finset.mem_filter] at h1 h2
    omega
  have hcard : S.card = Slo.card + Shi.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlo_card : Slo.card ≤ 2 ^ m := by
    have hsub : Slo ⊆ Finset.range (2 ^ m) := by
      intro p hp
      simp only [Slo, Finset.mem_filter] at hp
      exact Finset.mem_range.mpr hp.2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hlo_mul : m * Slo.card ≤ i := by
    calc m * Slo.card ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul Nat.lt_two_pow_self.le hlo_card
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (Nat.log 2 i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hhi_sub : Shi ⊆ (Finset.Icc 1 i).filter Nat.Prime := by
    intro p hp
    simp only [Shi, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.2.one_le, by omega⟩, hp.1.2⟩
  have hhi_pow : 2 ^ (m * Shi.card) ≤ 2 ^ (2 * i) := by
    calc 2 ^ (m * Shi.card) = (2 ^ m) ^ Shi.card := by rw [pow_mul]
      _ = ∏ _p ∈ Shi, 2 ^ m := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Shi, p := by
        apply Finset.prod_le_prod
        intro p hp
        simp only [Shi, Finset.mem_filter] at hp
        exact hp.2
      _ ≤ ∏ p ∈ (Finset.Icc 1 i).filter Nat.Prime, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le hhi_sub
        intro p hp _
        simp only [Finset.mem_filter] at hp
        exact hp.2.one_le
      _ ≤ 4 ^ i := c77_primorial_le_four_pow i
      _ = 2 ^ (2 * i) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hhi_mul : m * Shi.card ≤ 2 * i :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hhi_pow
  rw [hcard, Nat.mul_add]
  omega

private lemma c86_erdos699_of_j_pow_half_log_le (n i j : ℕ) (hi : 256 ≤ i) (hij : i < j)
    (hjn : j < n) (hbd : j ^ (Nat.log 2 i / 2) ≤ n ^ (Nat.log 2 i / 2 - 3)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  set m := Nat.log 2 i / 2
  set B := ((Finset.range i).filter Nat.Prime).card
  have hlog : 8 ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 8 ≤ i)
  have hm4 : 4 ≤ m := by omega
  have hmB : m * B ≤ 3 * i := c86_half_log_mul_prime_count_le i (by omega)
  have hexp : (m - 3) * i ≤ m * (i - B) := by
    rw [Nat.mul_sub, Nat.sub_mul]
    omega
  exact c85_erdos699_of_j_pow_le_n_pow_of_pi_le n i j (m - 3) m B
    (by omega) hij hjn (by omega) le_rfl hexp hbd

private lemma c86_erdos699_of_j_pow_le_n_pow_pred (n i j b : ℕ) (hb : 2 ≤ b)
    (hi : 2 ^ (6 * b) ≤ i) (hij : i < j) (hjn : j < n) (hbd : j ^ b ≤ n ^ (b - 1)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  set m := Nat.log 2 i / 2
  set B := ((Finset.range i).filter Nat.Prime).card
  have hlog : 6 * b ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by norm_num) hi
  have h3bm : 3 * b ≤ m := by omega
  have hi1 : 1 ≤ i := le_trans (Nat.one_le_pow _ _ (by norm_num)) hi
  have hmB : m * B ≤ 3 * i := c86_half_log_mul_prime_count_le i hi1
  have h3bB : 3 * (b * B) ≤ 3 * i := by
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right B h3bm) hmB
  have hbB : b * B ≤ i := by omega
  have hi2 : 2 ≤ i := by
    have h12 : 2 ^ 12 ≤ 2 ^ (6 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hexp : (b - 1) * i ≤ b * (i - B) := by
    rw [Nat.mul_sub, Nat.sub_mul, one_mul]
    omega
  exact c85_erdos699_of_j_pow_le_n_pow_of_pi_le n i j (b - 1) b B
    hi2 hij hjn (by omega) le_rfl hexp hbd

private lemma c86_erdos699_real_subpower_unconditional (ε : ℝ) (hε : 0 < ε) :
    ∃ I0 : ℕ, ∀ n i j : ℕ, I0 ≤ i → i < j → j < n → (j : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set b : ℕ := k + 2
  refine ⟨2 ^ (6 * b), ?_⟩
  intro n i j hi hij hjn hbd
  have hb2 : 2 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have h1b_le : (1 : ℝ) / (b : ℝ) ≤ ε := by
    have hk1 : (1 : ℝ) / ((k : ℝ) + 1) < ε := hk
    have hle : (1 : ℝ) / (b : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show k + 1 ≤ b by omega)
      exact this
    exact le_trans hle hk1.le
  have hexp_le : (1 - ε) * (b : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
    have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    rw [hcast]
    have hmul : (1 : ℝ) ≤ ε * (b : ℝ) := (div_le_iff₀ hb_pos).mp h1b_le
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by
      have h1 : 1 ≤ 2 ^ (6 * b) := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact_mod_cast this
  have hpow_r : ((j : ℝ) ^ b) ≤ ((n : ℝ) ^ (b - 1)) := by
    calc (j : ℝ) ^ b ≤ ((n : ℝ) ^ (1 - ε)) ^ b :=
          pow_le_pow_left₀ (by positivity) hbd b
      _ = (n : ℝ) ^ ((1 - ε) * (b : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - ε)) b, ← Real.rpow_mul (by positivity)]
      _ ≤ (n : ℝ) ^ (((b - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
      _ = (n : ℝ) ^ (b - 1) := Real.rpow_natCast (n : ℝ) (b - 1)
  have hpow_n : j ^ b ≤ n ^ (b - 1) := by exact_mod_cast hpow_r
  exact c86_erdos699_of_j_pow_le_n_pow_pred n i j b hb2 hi hij hjn hpow_n

private lemma c86_erdos699_polylog_of_const_psi_err (B : ℕ) (C : ℝ)
    (hpsi : ∀ᶠ m : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        C * (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 2)) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → i < j → 2 * j ≤ n →
      (n : ℝ) / (Real.log (n : ℝ)) ^ B ≤ (i : ℝ) →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  exact c80_erdos699_polylog_of_eventually_psi B
    (c82_eventually_inv_pow_of_const_inv_pow_succ B C
      (fun m => (∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)) hpsi)

private def c87_effT (m : ℕ) : ℕ :=
  if 9 ∣ m then 2 ^ m.factorization 2 else 2 ^ m.factorization 2 * 3 ^ m.factorization 3

private def c87_effQ (m : ℕ) : ℕ := m / c87_effT m

private lemma c87_two_three_pow_dvd (m : ℕ) :
    2 ^ m.factorization 2 * 3 ^ m.factorization 3 ∣ m := by
  have h2 : 2 ^ m.factorization 2 ∣ m := Nat.ordProj_dvd m 2
  have h3 : 3 ^ m.factorization 3 ∣ m := Nat.ordProj_dvd m 3
  have hcop : Nat.Coprime (2 ^ m.factorization 2) (3 ^ m.factorization 3) :=
    Nat.Coprime.pow _ _ (by decide)
  exact hcop.mul_dvd_of_dvd_of_dvd h2 h3

private lemma c87_effT_dvd (m : ℕ) : c87_effT m ∣ m := by
  unfold c87_effT
  split_ifs
  · exact Nat.ordProj_dvd m 2
  · exact c87_two_three_pow_dvd m

private lemma c87_effT_mul_effQ (m : ℕ) : c87_effT m * c87_effQ m = m :=
  Nat.mul_div_cancel' (c87_effT_dvd m)

private lemma c87_effQ_pos (m : ℕ) (hm : 0 < m) : 0 < c87_effQ m := by
  have hmul := c87_effT_mul_effQ m
  by_contra h0
  have hq0 : c87_effQ m = 0 := by omega
  rw [hq0, mul_zero] at hmul
  omega

private lemma c87_effT_cases (m : ℕ) :
    c87_effT m = 2 ^ m.factorization 2 ∨ c87_effT m = 3 * 2 ^ m.factorization 2 := by
  unfold c87_effT
  split_ifs with h9
  · exact Or.inl rfl
  · have h3le : m.factorization 3 ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ m.factorization 3 := by omega
      have h9dvd : 9 ∣ m :=
        dvd_trans (by
          calc 9 = 3 ^ 2 := by decide
            _ ∣ 3 ^ m.factorization 3 := Nat.pow_dvd_pow 3 h2le)
          (Nat.ordProj_dvd m 3)
      exact h9 h9dvd
    interval_cases h : m.factorization 3
    · left; simp only [pow_zero, mul_one]
    · right; simp only [pow_one, mul_comm]

private lemma c87_effQ_odd (m : ℕ) (hm : m ≠ 0) : ¬ 2 ∣ c87_effQ m := by
  intro h2
  have hmul := c87_effT_mul_effQ m
  have h2pow : 2 ^ m.factorization 2 ∣ c87_effT m := by
    unfold c87_effT
    split_ifs
    · exact dvd_refl _
    · exact dvd_mul_right _ _
  have hpow_succ : 2 ^ (m.factorization 2 + 1) ∣ m := by
    have hprod := mul_dvd_mul h2pow h2
    rw [hmul, ← pow_succ] at hprod
    exact hprod
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm).mp hpow_succ
  omega

private lemma c87_effQ_prime_ge_three (m p : ℕ) (hm : m ≠ 0) (hp : Nat.Prime p)
    (hdvd : p ∣ c87_effQ m) : 3 ≤ p := by
  have hp2 := hp.two_le
  by_contra hlt
  have hp_eq : p = 2 := by omega
  subst hp_eq
  exact c87_effQ_odd m hm hdvd

private lemma c87_effQ_nine_dvd_of_three_dvd (m : ℕ) (hm : m ≠ 0)
    (h3 : 3 ∣ c87_effQ m) : 9 ∣ m := by
  by_contra h9
  have hmul := c87_effT_mul_effQ m
  have h3pow : 3 ^ m.factorization 3 ∣ c87_effT m := by
    simp only [c87_effT, h9, ↓reduceIte]
    exact dvd_mul_left _ _
  have hpow_succ : 3 ^ (m.factorization 3 + 1) ∣ m := by
    have hprod := mul_dvd_mul h3pow h3
    rw [hmul, ← pow_succ] at hprod
    exact hprod
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) hm).mp hpow_succ
  omega

private lemma c87_six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h3 : Nat.factorial 3 = 6 := by decide
  rw [h3] at h
  have hd : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    ring
  linarith

private lemma c87_kummer_mod_pow_le {p n j r : ℕ} (hp : Nat.Prime p) (hj : j ≤ n)
    (hndvd : ¬ p ∣ n.choose j) (hrp : r < p) (hrn : r ≤ n) :
    ∀ e : ℕ, 1 ≤ e → p ^ e ∣ n - r → j % p ^ e ≤ r := by
  intro e
  induction e with
  | zero => intro h; omega
  | succ e ih =>
    intro _ hpe
    by_cases he0 : e = 0
    · subst he0
      simp only [Nat.zero_add, pow_one] at hpe ⊢
      obtain ⟨q, hq⟩ := hpe
      have hn : n = r + p * q := by omega
      have h0 := (c70_kummer_base_p_digit_le hp hj hndvd 0).2
      simp only [pow_zero, Nat.div_one] at h0
      have hnmod : n % p = r := by
        rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrp]
      omega
    · have he1 : 1 ≤ e := by omega
      have hpe' : p ^ e ∣ n - r := dvd_trans (Nat.pow_dvd_pow p (by omega)) hpe
      have hmod_e := ih he1 hpe'
      obtain ⟨q, hq⟩ := hpe
      have hn : n = r + p ^ (e + 1) * q := by omega
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hr_lt_pe : r < p ^ e := lt_of_lt_of_le hrp (Nat.le_self_pow (by omega) p)
      have hndiv : n / p ^ e = p * q := by
        rw [hn, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ hpe_pos,
            Nat.div_eq_of_lt hr_lt_pe, zero_add]
      have hk := (c70_kummer_base_p_digit_le hp hj hndvd e).2
      rw [hndiv, Nat.mul_mod_right] at hk
      have hjdiv0 : (j / p ^ e) % p = 0 := by omega
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hjdiv0
      have hj_eq : j = j % p ^ e + p ^ (e + 1) * t := by
        have h1 := Nat.div_add_mod j (p ^ e)
        rw [ht] at h1
        have h2 : p ^ (e + 1) * t = p ^ e * (p * t) := by rw [pow_succ]; ring
        linarith
      have hlt : j % p ^ e < p ^ (e + 1) :=
        lt_of_lt_of_le (Nat.mod_lt j hpe_pos) (Nat.pow_le_pow_right hp.pos (by omega))
      rw [hj_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact hmod_e

private lemma c87_effQ_prime_pow_mod_le {n j r p e : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hr : r < 3) (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j))
    (hp : Nat.Prime p) (he : 1 ≤ e) (hpe : p ^ e ∣ c87_effQ (n - r)) :
    j % p ^ e ≤ r := by
  have hnr_ne : n - r ≠ 0 := by omega
  have hp_dvd_Q : p ∣ c87_effQ (n - r) := dvd_trans (dvd_pow_self p (by omega)) hpe
  have hp3 : 3 ≤ p := c87_effQ_prime_ge_three (n - r) p hnr_ne hp hp_dvd_Q
  have hQ_dvd : c87_effQ (n - r) ∣ n - r := ⟨c87_effT (n - r), by rw [mul_comm]; exact (c87_effT_mul_effQ _).symm⟩
  have hpe_nr : p ^ e ∣ n - r := dvd_trans hpe hQ_dvd
  have hnr_dvd_prod : n - r ∣ n * (n - 1) * (n - 2) := by
    interval_cases r
    · exact dvd_mul_of_dvd_left (dvd_mul_right n (n - 1)) (n - 2)
    · exact dvd_mul_of_dvd_left (dvd_mul_left (n - 1) n) (n - 2)
    · exact dvd_mul_left (n - 2) (n * (n - 1))
  have hp_choose3 : p ∣ n.choose 3 := by
    have h6 := c87_six_mul_choose_three n
    by_cases hp3eq : p = 3
    · subst hp3eq
      have h9 : 9 ∣ n - r := c87_effQ_nine_dvd_of_three_dvd (n - r) hnr_ne hp_dvd_Q
      have h9prod : 9 ∣ 6 * n.choose 3 := by rw [h6]; exact dvd_trans h9 hnr_dvd_prod
      obtain ⟨k, hk⟩ := h9prod
      have h3c : 3 ∣ 2 * n.choose 3 := ⟨k, by omega⟩
      exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3c |>.resolve_left (by decide)
    · have hp_prod : p ∣ 6 * n.choose 3 := by
        rw [h6]; exact dvd_trans (dvd_trans hp_dvd_Q hQ_dvd) hnr_dvd_prod
      have hnot6 : ¬ p ∣ 6 := by
        intro h6d
        have hle := Nat.le_of_dvd (by decide) h6d
        have hp4 : 4 ≤ p := by omega
        interval_cases p
        · exact absurd hp (by decide)
        · exact absurd h6d (by decide)
        · exact absurd hp (by decide)
      exact (hp.dvd_mul.mp hp_prod).resolve_left hnot6
  have hndvd_j : ¬ p ∣ n.choose j := fun hj_dvd =>
    hno p hp hp3 (Nat.dvd_gcd hp_choose3 hj_dvd)
  exact c87_kummer_mod_pow_le hp (by omega) hndvd_j (by omega) (by omega) e he hpe_nr

private lemma c87_dvd_of_prime_pow_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p e, Nat.Prime p → 1 ≤ e → p ^ e ∣ a → p ^ e ∣ b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases h0 : a.factorization p = 0
  · omega
  · have hmem : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr h0
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem
    have hpe : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
    have hpb : p ^ a.factorization p ∣ b := h p (a.factorization p) hp (by omega) hpe
    exact (hp.pow_dvd_iff_le_factorization hb).mp hpb

private lemma c87_coprime_of_sub_eq_one {a b : ℕ} (h : a = b + 1) : Nat.Coprime a b := by
  rw [h]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left b)

private lemma c87_coprime_of_dvd_sub_two_odd {x z a b : ℕ} (hab : a = b + 2)
    (hx : x ∣ a) (hz : z ∣ b) (hodd : ¬ 2 ∣ x) : Nat.Coprime x z := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hgx : x.gcd z ∣ x := Nat.gcd_dvd_left x z
  have hga : x.gcd z ∣ a := dvd_trans hgx hx
  have hgb : x.gcd z ∣ b := dvd_trans (Nat.gcd_dvd_right x z) hz
  have hg2 : x.gcd z ∣ 2 := by
    have hsub := Nat.dvd_sub hga hgb
    have : a - b = 2 := by omega
    rwa [this] at hsub
  have hle := Nat.le_of_dvd (by decide) hg2
  have hpos : 0 < x.gcd z := Nat.pos_of_dvd_of_pos hg2 (by decide)
  by_contra hne
  have h2 : x.gcd z = 2 := by omega
  rw [h2] at hgx
  exact hodd hgx

private lemma c87_i3_six_factor {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j)) :
    let w := c87_effQ n
    let u := (c87_effQ (n - 1)).gcd j
    let v := (c87_effQ (n - 1)).gcd (j - 1)
    let x := (c87_effQ (n - 2)).gcd j
    let y := (c87_effQ (n - 2)).gcd (j - 1)
    let z := (c87_effQ (n - 2)).gcd (j - 2)
    w ∣ j ∧ u * v = c87_effQ (n - 1) ∧ x * y * z = c87_effQ (n - 2) := by
  intro w u v x y z
  have hw_ne : w ≠ 0 := Nat.ne_of_gt (c87_effQ_pos n (by omega))
  have hq1_ne : c87_effQ (n - 1) ≠ 0 := Nat.ne_of_gt (c87_effQ_pos (n - 1) (by omega))
  have hq2_ne : c87_effQ (n - 2) ≠ 0 := Nat.ne_of_gt (c87_effQ_pos (n - 2) (by omega))
  have hw_dvd : w ∣ j := by
    apply c87_dvd_of_prime_pow_dvd hw_ne (by omega)
    intro p e hp he hpe
    have hmod := c87_effQ_prime_pow_mod_le hj hn (r := 0) (by decide) hno hp he (by simpa using hpe)
    exact Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp hmod)
  have huv_eq : u * v = c87_effQ (n - 1) := by
    have hcop : Nat.Coprime u v :=
      (c87_coprime_of_sub_eq_one (a := j) (b := j - 1) (by omega)).coprime_dvd_left
        (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hdvd1 : u * v ∣ c87_effQ (n - 1) :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have huv_ne : u * v ≠ 0 := mul_ne_zero (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega)))
      (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega)))
    have hdvd2 : c87_effQ (n - 1) ∣ u * v := by
      apply c87_dvd_of_prime_pow_dvd hq1_ne huv_ne
      intro p e hp he hpe
      have hmod := c87_effQ_prime_pow_mod_le hj hn (r := 1) (by decide) hno hp he hpe
      rcases Nat.le_succ_iff.mp hmod with h0 | h1
      · exact dvd_mul_of_dvd_left (Nat.dvd_gcd hpe (Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp h0))) v
      · have hd1 : p ^ e ∣ j - 1 := by
          have hdiv := Nat.div_add_mod j (p ^ e)
          rw [h1] at hdiv
          exact ⟨j / p ^ e, by omega⟩
        exact dvd_mul_of_dvd_right (Nat.dvd_gcd hpe hd1) u
    exact Nat.dvd_antisymm hdvd1 hdvd2
  have hxyz_eq : x * y * z = c87_effQ (n - 2) := by
    have hxy : Nat.Coprime x y :=
      (c87_coprime_of_sub_eq_one (a := j) (b := j - 1) (by omega)).coprime_dvd_left
        (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hyz : Nat.Coprime y z :=
      (c87_coprime_of_sub_eq_one (a := j - 1) (b := j - 2) (by omega)).coprime_dvd_left
        (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hx_odd : ¬ 2 ∣ x := fun h2 =>
      c87_effQ_odd (n - 2) (by omega) (dvd_trans h2 (Nat.gcd_dvd_left _ _))
    have hxz : Nat.Coprime x z :=
      c87_coprime_of_dvd_sub_two_odd (a := j) (b := j - 2) (by omega)
        (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) hx_odd
    have hdvd1 : x * y * z ∣ c87_effQ (n - 2) :=
      (hxz.mul_left hyz).mul_dvd_of_dvd_of_dvd
        (hxy.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_left _ _)
    have hxyz_ne : x * y * z ≠ 0 := mul_ne_zero
      (mul_ne_zero (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega)))
        (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega))))
      (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega)))
    have hdvd2 : c87_effQ (n - 2) ∣ x * y * z := by
      apply c87_dvd_of_prime_pow_dvd hq2_ne hxyz_ne
      intro p e hp he hpe
      have hmod := c87_effQ_prime_pow_mod_le hj hn (r := 2) (by decide) hno hp he hpe
      rcases Nat.le_succ_iff.mp hmod with hle1 | h2
      · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_gcd hpe (Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp h0))) y) z
        · have hd1 : p ^ e ∣ j - 1 := by
            have hdiv := Nat.div_add_mod j (p ^ e)
            rw [h1] at hdiv
            exact ⟨j / p ^ e, by omega⟩
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_gcd hpe hd1) x) z
      · have hd2 : p ^ e ∣ j - 2 := by
          have hdiv := Nat.div_add_mod j (p ^ e)
          rw [h2] at hdiv
          exact ⟨j / p ^ e, by omega⟩
        exact dvd_mul_of_dvd_right (Nat.dvd_gcd hpe hd2) (x * y)
    exact Nat.dvd_antisymm hdvd1 hdvd2
  exact ⟨hw_dvd, huv_eq, hxyz_eq⟩

private lemma c87_effQ_coprime_triple {n : ℕ} (hn : 3 ≤ n) :
    Nat.Coprime (c87_effQ n) (c87_effQ (n - 1)) ∧
    Nat.Coprime (c87_effQ (n - 1)) (c87_effQ (n - 2)) ∧
    Nat.Coprime (c87_effQ n) (c87_effQ (n - 2)) := by
  have hQ0 : c87_effQ n ∣ n := ⟨c87_effT n, by rw [mul_comm]; exact (c87_effT_mul_effQ n).symm⟩
  have hQ1 : c87_effQ (n - 1) ∣ n - 1 := ⟨c87_effT (n - 1), by rw [mul_comm]; exact (c87_effT_mul_effQ _).symm⟩
  have hQ2 : c87_effQ (n - 2) ∣ n - 2 := ⟨c87_effT (n - 2), by rw [mul_comm]; exact (c87_effT_mul_effQ _).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (c87_coprime_of_sub_eq_one (a := n) (b := n - 1) (by omega)).coprime_dvd_left hQ0
      |>.coprime_dvd_right hQ1
  · exact (c87_coprime_of_sub_eq_one (a := n - 1) (b := n - 2) (by omega)).coprime_dvd_left hQ1
      |>.coprime_dvd_right hQ2
  · exact c87_coprime_of_dvd_sub_two_odd (a := n) (b := n - 2) (by omega) hQ0 hQ2
      (c87_effQ_odd n (by omega))

private lemma c87_i3_master_div_and_bound {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j)) :
    c87_effQ n ^ 3 * c87_effQ (n - 1) * c87_effQ (n - 2) ≤ j * (n - j) * (n - 2 * j) ∧
    c87_effQ n * c87_effQ (n - 1) * c87_effQ (n - 2) ∣ j * (j - 1) * (j - 2) := by
  have h6 := c87_i3_six_factor hj hn hno
  dsimp only at h6
  obtain ⟨hw_j, huv, hxyz⟩ := h6
  set w := c87_effQ n
  set u := (c87_effQ (n - 1)).gcd j
  set v := (c87_effQ (n - 1)).gcd (j - 1)
  set x := (c87_effQ (n - 2)).gcd j
  set y := (c87_effQ (n - 2)).gcd (j - 1)
  set z := (c87_effQ (n - 2)).gcd (j - 2)
  obtain ⟨hc01, hc12, hc02⟩ := c87_effQ_coprime_triple (by omega : 3 ≤ n)
  have hu1 : u ∣ c87_effQ (n - 1) := Nat.gcd_dvd_left _ _
  have hv1 : v ∣ c87_effQ (n - 1) := Nat.gcd_dvd_left _ _
  have hx2 : x ∣ c87_effQ (n - 2) := Nat.gcd_dvd_left _ _
  have hy2 : y ∣ c87_effQ (n - 2) := Nat.gcd_dvd_left _ _
  have hz2 : z ∣ c87_effQ (n - 2) := Nat.gcd_dvd_left _ _
  have hQ0 : w ∣ n := ⟨c87_effT n, by rw [mul_comm]; exact (c87_effT_mul_effQ n).symm⟩
  have hQ1 : c87_effQ (n - 1) ∣ n - 1 := ⟨c87_effT (n - 1), by rw [mul_comm]; exact (c87_effT_mul_effQ _).symm⟩
  have hQ2 : c87_effQ (n - 2) ∣ n - 2 := ⟨c87_effT (n - 2), by rw [mul_comm]; exact (c87_effT_mul_effQ _).symm⟩
  have hwux_dvd : w * u * x ∣ j :=
    ((hc02.coprime_dvd_right hx2).mul_left (hc12.coprime_dvd_left hu1 |>.coprime_dvd_right hx2)).mul_dvd_of_dvd_of_dvd
      ((hc01.coprime_dvd_right hu1).mul_dvd_of_dvd_of_dvd hw_j (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)
  have hw_nj : w ∣ n - j := Nat.dvd_sub hQ0 hw_j
  have hv_nj : v ∣ n - j := by
    have hsub := Nat.dvd_sub (dvd_trans hv1 hQ1) (Nat.gcd_dvd_right (c87_effQ (n - 1)) (j - 1))
    have : n - 1 - (j - 1) = n - j := by omega
    rwa [this] at hsub
  have hz_nj : z ∣ n - j := by
    have hsub := Nat.dvd_sub (dvd_trans hz2 hQ2) (Nat.gcd_dvd_right (c87_effQ (n - 2)) (j - 2))
    have : n - 2 - (j - 2) = n - j := by omega
    rwa [this] at hsub
  have hwvz_dvd : w * v * z ∣ n - j :=
    ((hc02.coprime_dvd_right hz2).mul_left (hc12.coprime_dvd_left hv1 |>.coprime_dvd_right hz2)).mul_dvd_of_dvd_of_dvd
      ((hc01.coprime_dvd_right hv1).mul_dvd_of_dvd_of_dvd hw_nj hv_nj) hz_nj
  have hw_n2j : w ∣ n - 2 * j := Nat.dvd_sub hQ0 (dvd_mul_of_dvd_right hw_j 2)
  have hy_n2j : y ∣ n - 2 * j := by
    have hsub := Nat.dvd_sub (dvd_trans hy2 hQ2) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (c87_effQ (n - 2)) (j - 1)) 2)
    have : n - 2 - 2 * (j - 1) = n - 2 * j := by omega
    rwa [this] at hsub
  have hwy_dvd : w * y ∣ n - 2 * j :=
    (hc02.coprime_dvd_right hy2).mul_dvd_of_dvd_of_dvd hw_n2j hy_n2j
  have hvy_dvd : v * y ∣ j - 1 :=
    (hc12.coprime_dvd_left hv1 |>.coprime_dvd_right hy2).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  constructor
  · have h1 : w * u * x ≤ j := Nat.le_of_dvd (by omega) hwux_dvd
    have h2 : w * v * z ≤ n - j := Nat.le_of_dvd (by omega) hwvz_dvd
    have h3 : w * y ≤ n - 2 * j := Nat.le_of_dvd (by omega) hwy_dvd
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hring : (w * u * x) * (w * v * z) * (w * y) = w ^ 3 * (u * v) * (x * y * z) := by ring
    rw [hring, huv, hxyz] at hprod
    exact hprod
  · have hdvd := mul_dvd_mul (mul_dvd_mul hwux_dvd hvy_dvd) (Nat.gcd_dvd_right (c87_effQ (n - 2)) (j - 2))
    have hring : (w * u * x) * (v * y) * z = w * (u * v) * (x * y * z) := by ring
    rw [hring, huv, hxyz] at hdvd
    exact hdvd

private lemma c87_effT_eq_one_of_coprime_six {m : ℕ} (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    c87_effT m = 1 := by
  have hv2 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2
  have hv3 : m.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
  unfold c87_effT
  split_ifs <;> simp only [hv2, hv3, pow_zero, mul_one]

private lemma c87_erdos699_i3_n16 (j : ℕ) (hj : 3 < j) (hn : 2 * j + 2 ≤ 16) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ ((16 : ℕ).choose 3).gcd ((16 : ℕ).choose j) := by
  have hj7 : j ≤ 7 := by omega
  interval_cases j
  · exact ⟨5, by decide, by decide, by decide⟩
  · exact ⟨7, by decide, by decide, by decide⟩
  · exact ⟨7, by decide, by decide, by decide⟩
  · exact ⟨5, by decide, by decide, by decide⟩

private lemma c88_effT12_prod_le_six {n : ℕ} (h4 : 4 ∣ n) (hn : 4 ≤ n) :
    c87_effT (n - 1) * c87_effT (n - 2) ≤ 6 := by
  have h1_odd : ¬ 2 ∣ n - 1 := by omega
  have h2_n4 : ¬ 4 ∣ n - 2 := by omega
  have ht1_dvd : c87_effT (n - 1) ∣ n - 1 := c87_effT_dvd (n - 1)
  have ht2_dvd : c87_effT (n - 2) ∣ n - 2 := c87_effT_dvd (n - 2)
  have hp1 : 2 ^ (n - 1).factorization 2 = 1 := by
    rw [Nat.factorization_eq_zero_of_not_dvd h1_odd, pow_zero]
  have hp2 : 2 ^ (n - 2).factorization 2 ≤ 2 := by
    by_contra hlt
    have hk2 : 2 ≤ (n - 2).factorization 2 := by
      by_contra hk1
      have hle : (n - 2).factorization 2 ≤ 1 := by omega
      have hpow : 2 ^ (n - 2).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle
      omega
    have h4p : 4 ∣ 2 ^ (n - 2).factorization 2 := Nat.pow_dvd_pow 2 hk2
    have h4t : 4 ∣ c87_effT (n - 2) := by
      rcases c87_effT_cases (n - 2) with h | h <;> rw [h]
      · exact h4p
      · exact dvd_mul_of_dvd_right h4p 3
    exact h2_n4 (dvd_trans h4t ht2_dvd)
  rcases c87_effT_cases (n - 1) with h1 | h1 <;>
    rcases c87_effT_cases (n - 2) with h2 | h2
  · rw [h1, h2, hp1]; omega
  · rw [h1, h2, hp1]; omega
  · rw [h1, h2, hp1]; omega
  · have h31 : 3 ∣ n - 1 := dvd_trans (by rw [h1]; exact dvd_mul_right 3 _) ht1_dvd
    have h32 : 3 ∣ n - 2 := dvd_trans (by rw [h2]; exact dvd_mul_right 3 _) ht2_dvd
    omega

private lemma c88_effT12_prod_le_two {n : ℕ} (h12 : 12 ∣ n) (hn : 12 ≤ n) :
    c87_effT (n - 1) * c87_effT (n - 2) ≤ 2 := by
  have ht1 : c87_effT (n - 1) = 1 :=
    c87_effT_eq_one_of_coprime_six (by omega) (by omega)
  have h3_n2 : ¬ 3 ∣ n - 2 := by omega
  have h4_n2 : ¬ 4 ∣ n - 2 := by omega
  have ht2_dvd : c87_effT (n - 2) ∣ n - 2 := c87_effT_dvd (n - 2)
  have ht2_eq : c87_effT (n - 2) = 2 ^ (n - 2).factorization 2 := by
    rcases c87_effT_cases (n - 2) with h | h
    · exact h
    · exact False.elim (h3_n2 (dvd_trans (by rw [h]; exact dvd_mul_right 3 _) ht2_dvd))
  have hpow : 2 ^ (n - 2).factorization 2 ≤ 2 := by
    by_contra hlt
    have hk2 : 2 ≤ (n - 2).factorization 2 := by
      by_contra hk1
      have hle : (n - 2).factorization 2 ≤ 1 := by omega
      have hp1 : 2 ^ (n - 2).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle
      omega
    have h4p : 4 ∣ 2 ^ (n - 2).factorization 2 := Nat.pow_dvd_pow 2 hk2
    exact h4_n2 (dvd_trans (by rw [ht2_eq]; exact h4p) ht2_dvd)
  rw [ht1, ht2_eq]; omega

private lemma c88_kummer_mod_pow_le {p n j : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ p ∣ n.choose j) :
    ∀ e : ℕ, j % p ^ e ≤ n % p ^ e := by
  intro e
  induction e generalizing n j with
  | zero => simp only [pow_zero, Nat.mod_one, le_refl]
  | succ e ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hluc : n.choose j ≡ (n % p).choose (j % p) * (n / p).choose (j / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hndvd_prod : ¬ p ∣ (n % p).choose (j % p) * (n / p).choose (j / p) := fun hd =>
      hndvd (Nat.dvd_iff_mod_eq_zero.mpr (hluc.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    have h0 : j % p ≤ n % p := by
      by_contra hlt
      have hgt : n % p < j % p := Nat.lt_of_not_ge hlt
      have hm : ¬ p ∣ (n % p).choose (j % p) := fun h => hndvd_prod (dvd_mul_of_dvd_left h _)
      rw [Nat.choose_eq_zero_of_lt hgt] at hm
      exact hm (dvd_zero p)
    have h1 : (j / p) % p ^ e ≤ (n / p) % p ^ e :=
      ih (fun h => hndvd_prod (dvd_mul_of_dvd_right h _))
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul]
    exact Nat.add_le_add h0 (Nat.mul_le_mul_left p h1)

private lemma c88_odd_top_digit_gap_lower_bound {p n j k m : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hn : 2 * j ≤ n)
    (hndvd : ¬ p ∣ n.choose j) (htop : n / p ^ k = 2 * m + 1) :
    2 * j + p ^ k ≤ n + n % p ^ k ∧
      2 * j + (p - (n / p ^ (k - 1)) % p - 1) * p ^ (k - 1) < n ∧
      2 * j + (p - (n / p ^ (k - 1)) % p - 2) * p ^ (k - 1) < n + p ^ (k - 1) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hq_le : 2 * (j / p ^ k) ≤ n / p ^ k := by
    rw [Nat.le_div_iff_mul_le hpk_pos]
    calc 2 * (j / p ^ k) * p ^ k = 2 * (p ^ k * (j / p ^ k)) := by ring
      _ ≤ 2 * j := Nat.mul_le_mul_left 2 (Nat.mul_div_le j (p ^ k))
      _ ≤ n := hn
  have hmod : j % p ^ k ≤ n % p ^ k := c88_kummer_mod_pow_le hp hndvd k
  have hdj : p ^ k * (j / p ^ k) + j % p ^ k = j := Nat.div_add_mod j (p ^ k)
  have hdn : p ^ k * (n / p ^ k) + n % p ^ k = n := Nat.div_add_mod n (p ^ k)
  have h1 : 2 * j + p ^ k ≤ n + n % p ^ k := by
    have hmul : 2 * (p ^ k * (j / p ^ k)) + p ^ k ≤ p ^ k * (n / p ^ k) := by
      have h2m : 2 * (j / p ^ k) + 1 ≤ n / p ^ k := by omega
      calc 2 * (p ^ k * (j / p ^ k)) + p ^ k = p ^ k * (2 * (j / p ^ k) + 1) := by ring
        _ ≤ p ^ k * (n / p ^ k) := Nat.mul_le_mul_left (p ^ k) h2m
    omega
  set P := p ^ (k - 1)
  have hP_pos : 0 < P := pow_pos hp.pos (k - 1)
  have hpk_eq : p ^ k = P * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hrem_lt : n % p ^ k < ((n / P) % p + 1) * P := by
    rw [hpk_eq, Nat.mod_mul]
    have hltP : n % P < P := Nat.mod_lt n hP_pos
    have hcomm : P * ((n / P) % p) = ((n / P) % p) * P := Nat.mul_comm _ _
    linarith
  have hd_lt : (n / P) % p < p := Nat.mod_lt _ hp.pos
  have hsplit : (p - (n / P) % p - 1) * P + ((n / P) % p + 1) * P = p ^ k := by
    rw [← Nat.add_mul, hpk_eq, Nat.mul_comm P p]
    congr 1; omega
  have h2 : 2 * j + (p - (n / P) % p - 1) * P < n := by omega
  have h3 : 2 * j + (p - (n / P) % p - 2) * P < n + P := by
    have hle : (p - (n / P) % p - 2) * P ≤ (p - (n / P) % p - 1) * P :=
      Nat.mul_le_mul_right P (by omega)
    omega
  exact ⟨h1, h2, h3⟩

private lemma c88_i3_effQ_prime_dvd_choose_three {n r p : ℕ}
    (hn : 3 ≤ n) (hr : r < 3) (hp : Nat.Prime p) (hdvd : p ∣ c87_effQ (n - r)) :
    3 ≤ p ∧ p ∣ n.choose 3 := by
  have hnr_ne : n - r ≠ 0 := by omega
  have hp3 : 3 ≤ p := c87_effQ_prime_ge_three (n - r) p hnr_ne hp hdvd
  have hnr_dvd_prod : n - r ∣ n * (n - 1) * (n - 2) := by
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · simp only [Nat.sub_zero]
      exact dvd_mul_of_dvd_left (dvd_mul_right n (n - 1)) (n - 2)
    · exact dvd_mul_of_dvd_left (dvd_mul_left (n - 1) n) (n - 2)
    · exact dvd_mul_left (n - 2) (n * (n - 1))
  have h6 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := c87_six_mul_choose_three n
  refine ⟨hp3, ?_⟩
  by_cases h3 : p = 3
  · subst h3
    have h9 : 9 ∣ n - r := c87_effQ_nine_dvd_of_three_dvd (n - r) hnr_ne hdvd
    have h9p : 9 ∣ 6 * n.choose 3 := by rw [h6]; exact dvd_trans h9 hnr_dvd_prod
    rcases h9p with ⟨k, hk⟩
    have h3_dvd : 3 ∣ 2 * n.choose 3 := ⟨k, by omega⟩
    exact ((Nat.Prime.dvd_mul hp).mp h3_dvd).resolve_left (by decide)
  · have hp_dvd_nr : p ∣ n - r := by
      rw [← c87_effT_mul_effQ (n - r)]
      exact dvd_mul_of_dvd_right hdvd _
    have hp_dvd_6c : p ∣ 6 * n.choose 3 := by rw [h6]; exact dvd_trans hp_dvd_nr hnr_dvd_prod
    have hndvd6 : ¬ p ∣ 6 := by
      intro h6d
      rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 from h6d) with h2 | h3'
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3'; omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd6).dvd_of_dvd_mul_left hp_dvd_6c

private lemma c88_i3_T0_prod_bound {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ c, 1 ≤ c ∧ 2 * c < c87_effT n ∧ j = c * c87_effQ n ∧
      c87_effQ (n - 1) * c87_effQ (n - 2) ≤ c * (c87_effT n - c) * (c87_effT n - 2 * c) := by
  have hQ0_pos : 0 < c87_effQ n := c87_effQ_pos n (by omega)
  have hQ0_dvd_j : c87_effQ n ∣ j := by
    apply c87_dvd_of_prime_pow_dvd (ne_of_gt hQ0_pos) (by omega)
    intro p e hp he hpe
    have hmod := c87_effQ_prime_pow_mod_le hj hn (by omega : 0 < 3) hno hp he (by simpa using hpe)
    exact Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp hmod)
  rcases hQ0_dvd_j with ⟨c, hc⟩
  have hjeq : j = c * c87_effQ n := by rw [hc, Nat.mul_comm]
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, zero_mul] at hjeq; omega
  have hn_eq : c87_effT n * c87_effQ n = n := c87_effT_mul_effQ n
  have hc2 : 2 * c < c87_effT n := by
    have hlt : 2 * c * c87_effQ n < c87_effT n * c87_effQ n := by
      rw [hn_eq, show 2 * c * c87_effQ n = 2 * j by rw [hjeq]; ring]; omega
    exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
  have hmaster := (c87_i3_master_div_and_bound hj hn hno).1
  have hnj : n - j = (c87_effT n - c) * c87_effQ n := by
    calc n - j = c87_effT n * c87_effQ n - c * c87_effQ n := by rw [hn_eq, hjeq]
      _ = (c87_effT n - c) * c87_effQ n := (Nat.sub_mul _ _ _).symm
  have hn2j : n - 2 * j = (c87_effT n - 2 * c) * c87_effQ n := by
    calc n - 2 * j = c87_effT n * c87_effQ n - 2 * c * c87_effQ n := by
          rw [hn_eq, hjeq, Nat.mul_assoc]
      _ = (c87_effT n - 2 * c) * c87_effQ n := (Nat.sub_mul _ _ _).symm
  have hrhs : j * (n - j) * (n - 2 * j) =
      c87_effQ n ^ 3 * (c * (c87_effT n - c) * (c87_effT n - 2 * c)) := by
    rw [hnj, hn2j, hjeq]; ring
  have hlhs : c87_effQ n ^ 3 * c87_effQ (n - 1) * c87_effQ (n - 2) =
      c87_effQ n ^ 3 * (c87_effQ (n - 1) * c87_effQ (n - 2)) := by ring
  rw [hlhs, hrhs] at hmaster
  exact ⟨c, hc1, hc2, hjeq, Nat.le_of_mul_le_mul_left hmaster (pow_pos hQ0_pos 3)⟩

private lemma c88_erdos699_i3_n12_n24 {n j : ℕ} (hn_eq : n = 12 ∨ n = 24)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  rcases hn_eq with rfl | rfl
  · have hcases : j = 4 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨5, by decide, by decide, by decide⟩
    · exact ⟨11, by decide, by decide, by decide⟩
  · refine ⟨23, by decide, by decide, Nat.dvd_gcd (by decide) ?_⟩
    by_contra hndvd
    have hmod := c88_kummer_mod_pow_le (by decide : Nat.Prime 23) hndvd 1
    have hj_mod : j % 23 = j := Nat.mod_eq_of_lt (by omega)
    omega

private lemma c89_cubic_bound_ten {T c : ℕ} (hc : 2 * c < T) :
    10 * (c * (T - c) * (T - 2 * c)) ≤ T ^ 3 := by
  have hsq : (10 * (c * (T - c) * (T - 2 * c))) ^ 2 ≤ (T ^ 3) ^ 2 := by
    zify [show c ≤ T by omega, show 2 * c ≤ T by omega]
    have hTc : (0 : ℤ) ≤ (T : ℤ) - c := by omega
    have hid :
        ((T : ℤ) ^ 3) ^ 2 - 108 * ((c : ℤ) * ((T : ℤ) - c) * ((T : ℤ) - 2 * c)) ^ 2 =
          (6 * (c : ℤ) * ((T : ℤ) - c) - (T : ℤ) ^ 2) ^ 2 *
            (12 * (c : ℤ) * ((T : ℤ) - c) + (T : ℤ) ^ 2) := by ring
    have hnn : 0 ≤ (6 * (c : ℤ) * ((T : ℤ) - c) - (T : ℤ) ^ 2) ^ 2 *
        (12 * (c : ℤ) * ((T : ℤ) - c) + (T : ℤ) ^ 2) := by positivity
    have hsq2 : 0 ≤ ((c : ℤ) * ((T : ℤ) - c) * ((T : ℤ) - 2 * c)) ^ 2 := sq_nonneg _
    linarith
  by_contra hlt
  have hlt' : T ^ 3 < 10 * (c * (T - c) * (T - 2 * c)) := by omega
  have hpow : (T ^ 3) ^ 2 < (10 * (c * (T - c) * (T - 2 * c))) ^ 2 :=
    Nat.pow_lt_pow_left hlt' (by norm_num)
  omega

private lemma c89_i3_odd_top_digit_excl {n j r p k m : ℕ}
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) (hr : r < 3)
    (hp : Nat.Prime p) (hdvd : p ∣ c87_effQ (n - r))
    (hk : 1 ≤ k) (htop : n / p ^ k = 2 * m + 1)
    (hcut : n + n % p ^ k < 2 * j + p ^ k) :
    ∃ q, Nat.Prime q ∧ 3 ≤ q ∧ q ∣ (n.choose 3).gcd (n.choose j) := by
  obtain ⟨hp3, hpc3⟩ := c88_i3_effQ_prime_dvd_choose_three (by omega) hr hp hdvd
  by_cases hpcj : p ∣ n.choose j
  · exact ⟨p, hp, hp3, Nat.dvd_gcd hpc3 hpcj⟩
  · exfalso
    have hbd := (c88_odd_top_digit_gap_lower_bound hp hk (by omega) hpcj htop).1
    omega

private lemma c89_i3_even_Q1_prime_pow_le_gap {n j p k : ℕ}
    (heven : Even n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j))
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hQ : p ∣ c87_effQ (n - 1)) (hdvd : p ^ k ∣ n - 1) :
    p ^ k ≤ n - 2 * j + 1 := by
  obtain ⟨hp3, _⟩ := c88_i3_effQ_prime_dvd_choose_three (by omega) (by omega) hp hQ
  have hpk3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
  rcases hdvd with ⟨q, hq⟩
  rcases heven with ⟨t, ht⟩
  have hqodd : q % 2 = 1 := by
    by_contra hq0
    have h2q : 2 ∣ q := by omega
    have h2n1 : 2 ∣ n - 1 := by
      rw [hq]
      exact dvd_mul_of_dvd_right h2q _
    omega
  have hdiv : n / p ^ k = 2 * (q / 2) + 1 := by
    have hn1 : n = p ^ k * q + 1 := by omega
    rw [hn1, Nat.mul_add_div (by omega : 0 < p ^ k), Nat.div_eq_of_lt (by omega : 1 < p ^ k)]
    omega
  have hmod : n % p ^ k = 1 := by
    have hn1 : n = p ^ k * q + 1 := by omega
    rw [hn1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ k)]
  by_contra hlt
  have hcut : n + n % p ^ k < 2 * j + p ^ k := by omega
  obtain ⟨r, hrp, hr3, hrdvd⟩ :=
    c89_i3_odd_top_digit_excl hj hn (by omega) hp hQ hk hdiv hcut
  exact hno r hrp hr3 hrdvd

private lemma c89_prime_ge_five_dvd_effQ {m p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd : p ∣ m) :
    p ∣ c87_effQ m := by
  rw [← c87_effT_mul_effQ m] at hd
  rcases hp.dvd_mul.mp hd with hT | hQ
  · exfalso
    rcases c87_effT_cases m with h1 | h2
    · rw [h1] at hT; have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hT); omega
    · rw [h2] at hT
      rcases hp.dvd_mul.mp hT with h3 | h2p
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2p); omega
  · exact hQ

private lemma c89_erdos699_i3_n48 {j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ 48) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ ((48 : ℕ).choose 3).gcd ((48 : ℕ).choose j) := by
  by_contra hno
  have hno' : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ ((48 : ℕ).choose 3).gcd ((48 : ℕ).choose j) :=
    fun q hq hq3 hd => hno ⟨q, hq, hq3, hd⟩
  have h47 : 47 ∣ c87_effQ 47 := c89_prime_ge_five_dvd_effQ (by norm_num) (by norm_num) (dvd_refl 47)
  have hbd := c89_i3_even_Q1_prime_pow_le_gap ⟨24, by norm_num⟩ hj hn hno' (by norm_num) (by norm_num) h47 (by norm_num : 47 ^ 1 ∣ 48 - 1)
  omega

private lemma c89_i3_Q1_dvd_quad {n j c : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j))
    (hc1 : 1 ≤ c) (h2c : 2 * c < c87_effT n) (hj_eq : j = c * c87_effQ n) :
    c87_effQ (n - 1) ∣ c * (c87_effT n - c) := by
  have hQ1ne : c87_effQ (n - 1) ≠ 0 := by
    intro h0; have := c87_effT_mul_effQ (n - 1); rw [h0, mul_zero] at this; omega
  have hRne : c * (c87_effT n - c) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [← Nat.factorization_le_iff_dvd hQ1ne hRne]
  intro p
  by_cases he0 : (c87_effQ (n - 1)).factorization p = 0
  · simp only [he0, zero_le]
  · set e := (c87_effQ (n - 1)).factorization p
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr he0)
    have hpeQ1 : p ^ e ∣ c87_effQ (n - 1) := Nat.ordProj_dvd _ p
    have hpQ1 : p ∣ c87_effQ (n - 1) := dvd_trans (dvd_pow_self p he0) hpeQ1
    obtain ⟨hp3, hpc3⟩ := c88_i3_effQ_prime_dvd_choose_three (by omega) (by omega) hp hpQ1
    have hmod_le := c88_kummer_mod_pow_le hp (fun h => hno p hp hp3 (Nat.dvd_gcd hpc3 h)) e
    have hpe_n1 : p ^ e ∣ n - 1 := dvd_trans hpeQ1 ⟨c87_effT (n - 1), by rw [mul_comm]; exact (c87_effT_mul_effQ (n - 1)).symm⟩
    have hpe3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow he0 p)
    have hnmod : n % p ^ e = 1 := by
      rcases hpe_n1 with ⟨q, hq⟩; have hn1 : n = p ^ e * q + 1 := by omega
      rw [hn1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ e)]
    rw [hnmod] at hmod_le
    have hTn : c87_effT n * j = c * n := by
      calc c87_effT n * j = c * (c87_effT n * c87_effQ n) := by rw [hj_eq]; ring
        _ = c * n := by rw [c87_effT_mul_effQ n]
    have hdvd : p ^ e ∣ c * (c87_effT n - c) := by
      obtain ⟨r, hr_def⟩ : ∃ r, j % p ^ e = r := ⟨_, rfl⟩
      rw [hr_def] at hmod_le
      rcases (show r = 0 ∨ r = 1 by omega) with hj0 | hj1
      · have hpe_j : p ^ e ∣ c * c87_effQ n := by
          rw [← hj_eq]; exact Nat.dvd_of_mod_eq_zero (hr_def.trans hj0)
        have hcop := ((c87_effQ_coprime_triple (by omega)).1.symm).coprime_dvd_left hpeQ1
        exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right hpe_j) _
      · have hdm := Nat.div_add_mod j (p ^ e)
        have hpe_j1 : p ^ e ∣ j - 1 := ⟨j / p ^ e, by rw [hr_def, hj1] at hdm; omega⟩
        have hid : c87_effT n * (j - 1) + (c87_effT n - c) = c * (n - 1) := by
          zify [show 1 ≤ j by omega, show c ≤ c87_effT n by omega, show 1 ≤ n by omega] at hTn ⊢; linarith
        exact dvd_mul_of_dvd_right ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpe_j1 _)).mp (hid ▸ dvd_mul_of_dvd_right hpe_n1 c)) c
    exact (hp.pow_dvd_iff_le_factorization hRne).mp hdvd

private lemma c89_i3_Q2_dvd_cubic {n j c : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j))
    (hc1 : 1 ≤ c) (h2c : 2 * c < c87_effT n) (hj_eq : j = c * c87_effQ n) :
    c87_effQ (n - 2) ∣ c * (c87_effT n - c) * (c87_effT n - 2 * c) := by
  have hQ2ne : c87_effQ (n - 2) ≠ 0 := by
    intro h0; have := c87_effT_mul_effQ (n - 2); rw [h0, mul_zero] at this; omega
  have hRne : c * (c87_effT n - c) * (c87_effT n - 2 * c) ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
  rw [← Nat.factorization_le_iff_dvd hQ2ne hRne]
  intro p
  by_cases he0 : (c87_effQ (n - 2)).factorization p = 0
  · simp only [he0, zero_le]
  · set e := (c87_effQ (n - 2)).factorization p
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr he0)
    have hpeQ2 : p ^ e ∣ c87_effQ (n - 2) := Nat.ordProj_dvd _ p
    have hpQ2 : p ∣ c87_effQ (n - 2) := dvd_trans (dvd_pow_self p he0) hpeQ2
    obtain ⟨hp3, hpc3⟩ := c88_i3_effQ_prime_dvd_choose_three (by omega) (by omega) hp hpQ2
    have hmod_le := c88_kummer_mod_pow_le hp (fun h => hno p hp hp3 (Nat.dvd_gcd hpc3 h)) e
    have hpe_n2 : p ^ e ∣ n - 2 := dvd_trans hpeQ2 ⟨c87_effT (n - 2), by rw [mul_comm]; exact (c87_effT_mul_effQ (n - 2)).symm⟩
    have hpe3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow he0 p)
    have hnmod : n % p ^ e = 2 := by
      rcases hpe_n2 with ⟨q, hq⟩; have hn2 : n = p ^ e * q + 2 := by omega
      rw [hn2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 < p ^ e)]
    rw [hnmod] at hmod_le
    have hTn : c87_effT n * j = c * n := by
      calc c87_effT n * j = c * (c87_effT n * c87_effQ n) := by rw [hj_eq]; ring
        _ = c * n := by rw [c87_effT_mul_effQ n]
    have hdvd : p ^ e ∣ c * (c87_effT n - c) * (c87_effT n - 2 * c) := by
      obtain ⟨r, hr_def⟩ : ∃ r, j % p ^ e = r := ⟨_, rfl⟩
      rw [hr_def] at hmod_le
      have hdm := Nat.div_add_mod j (p ^ e)
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hj0 | hj1 | hj2
      · have hcop := ((c87_effQ_coprime_triple (by omega)).2.2.symm).coprime_dvd_left hpeQ2
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right (hj_eq ▸ Nat.dvd_of_mod_eq_zero (hr_def.trans hj0))) _) _
      · have hpe_j1 : p ^ e ∣ j - 1 := ⟨j / p ^ e, by rw [hr_def, hj1] at hdm; omega⟩
        have hid : c87_effT n * (j - 1) + (c87_effT n - 2 * c) = c * (n - 2) := by
          zify [show 1 ≤ j by omega, show 2 * c ≤ c87_effT n by omega, show 2 ≤ n by omega] at hTn ⊢; linarith
        exact dvd_mul_of_dvd_right ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpe_j1 _)).mp (hid ▸ dvd_mul_of_dvd_right hpe_n2 c)) _
      · have hpe_j2 : p ^ e ∣ j - 2 := ⟨j / p ^ e, by rw [hr_def, hj2] at hdm; omega⟩
        have hid : c87_effT n * (j - 2) + 2 * (c87_effT n - c) = c * (n - 2) := by
          zify [show 2 ≤ j by omega, show c ≤ c87_effT n by omega, show 2 ≤ n by omega] at hTn ⊢; linarith
        have hpe_2sub := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpe_j2 _)).mp (hid ▸ dvd_mul_of_dvd_right hpe_n2 c)
        have hcop2 : Nat.Coprime (p ^ e) 2 :=
          (hp.coprime_iff_not_dvd.mpr (fun h2 => by have := Nat.le_of_dvd (by norm_num) h2; omega)).pow_left e
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hcop2.dvd_of_dvd_mul_left hpe_2sub) c) _
    exact (hp.pow_dvd_iff_le_factorization hRne).mp hdvd

private lemma c89_i3_Q12_dvd_T0_cubic {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ c, 1 ≤ c ∧ 2 * c < c87_effT n ∧ j = c * c87_effQ n ∧
      c87_effQ (n - 1) ∣ c * (c87_effT n - c) ∧
      c87_effQ (n - 2) ∣ c * (c87_effT n - c) * (c87_effT n - 2 * c) ∧
      c87_effQ (n - 1) * c87_effQ (n - 2) ∣
        c * (c87_effT n - c) * (c87_effT n - 2 * c) ∧
      10 * (c87_effQ (n - 1) * c87_effQ (n - 2)) ≤ (c87_effT n) ^ 3 := by
  obtain ⟨c, hc1, h2c, hj_eq, _⟩ := c88_i3_T0_prod_bound hj hn hno
  have hQ1 := c89_i3_Q1_dvd_quad hj hn hno hc1 h2c hj_eq
  have hQ2 := c89_i3_Q2_dvd_cubic hj hn hno hc1 h2c hj_eq
  have hQ12 : c87_effQ (n - 1) * c87_effQ (n - 2) ∣
      c * (c87_effT n - c) * (c87_effT n - 2 * c) :=
    (c87_effQ_coprime_triple (by omega)).2.1.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hQ1 _) hQ2
  have hRpos : 0 < c * (c87_effT n - c) * (c87_effT n - 2 * c) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hle : c87_effQ (n - 1) * c87_effQ (n - 2) ≤ c * (c87_effT n - c) * (c87_effT n - 2 * c) :=
    Nat.le_of_dvd hRpos hQ12
  exact ⟨c, hc1, h2c, hj_eq, hQ1, hQ2, hQ12, le_trans (Nat.mul_le_mul_left 10 hle) (c89_cubic_bound_ten h2c)⟩

private lemma c89_i3_not_dvd_32_candidates {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (h32 : ¬ 32 ∣ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j)) :
    n = 12 ∨ n = 16 ∨ n = 24 ∨ n = 48 ∨ (n = 144 ∧ c87_effT 144 = 48) := by
  obtain ⟨c, hc1, h2c, _, hQ1, hQ2, _, hcub⟩ := c89_i3_Q12_dvd_T0_cubic hj hn hno
  have ha4 : n.factorization 2 ≤ 4 := by
    by_contra ha5
    exact h32 (dvd_trans (pow_dvd_pow 2 (by omega : 5 ≤ n.factorization 2)) (Nat.ordProj_dvd n 2))
  have hprod : 10 * ((n - 1) * (n - 2)) ≤
      (c87_effT (n - 1) * c87_effT (n - 2)) * (c87_effT n) ^ 3 := by
    have hmul : (n - 1) * (n - 2) =
        (c87_effT (n - 1) * c87_effT (n - 2)) * (c87_effQ (n - 1) * c87_effQ (n - 2)) := by
      calc (n - 1) * (n - 2)
          = (c87_effT (n - 1) * c87_effQ (n - 1)) * (c87_effT (n - 2) * c87_effQ (n - 2)) := by
              rw [c87_effT_mul_effQ, c87_effT_mul_effQ]
        _ = _ := by ring
    calc 10 * ((n - 1) * (n - 2))
        = (c87_effT (n - 1) * c87_effT (n - 2)) * (10 * (c87_effQ (n - 1) * c87_effQ (n - 2))) := by
            rw [hmul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcub
  have hT_cases : c87_effT n = 1 ∨ c87_effT n = 2 ∨ c87_effT n = 3 ∨ c87_effT n = 4 ∨
      c87_effT n = 6 ∨ c87_effT n = 8 ∨ c87_effT n = 12 ∨ c87_effT n = 16 ∨
      c87_effT n = 24 ∨ c87_effT n = 48 := by
    have h2v : n.factorization 2 = 0 ∨ n.factorization 2 = 1 ∨ n.factorization 2 = 2 ∨
        n.factorization 2 = 3 ∨ n.factorization 2 = 4 := by omega
    rcases c87_effT_cases n with hT | hT <;> rcases h2v with h | h | h | h | h <;> rw [h] at hT <;> norm_num at hT <;> omega
  have hTdvd : c87_effT n ∣ n := c87_effT_dvd n
  have hlt_of_bd : ∀ B M : ℕ, 10 * ((n - 1) * (n - 2)) ≤ M → M < 10 * ((B - 1) * (B - 2)) → n < B := by
    intro B M h1 h2; by_contra hge
    have := Nat.mul_le_mul (show B - 1 ≤ n - 1 by omega) (show B - 2 ≤ n - 2 by omega); omega
  rcases hT_cases with hT | hT | hT | hT | hT | hT | hT | hT | hT | hT
  · omega
  · omega
  · have h2n : ¬ 2 ∣ n := by
      intro h2
      have h1 : 1 ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h2)
      have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      have h2T : 2 ∣ c87_effT n := by
        rcases c87_effT_cases n with h | h
        · rw [h]; exact h2pow
        · rw [h]; exact dvd_mul_of_dvd_right h2pow 3
      rw [hT] at h2T
      norm_num at h2T
    have h3n : 3 ∣ n := hT ▸ hTdvd
    have hT2 : c87_effT (n - 2) = 1 := c87_effT_eq_one_of_coprime_six (by omega) (by omega)
    have hQ2eq : c87_effQ (n - 2) = n - 2 := by have := c87_effT_mul_effQ (n - 2); rw [hT2, one_mul] at this; exact this
    have hc_eq : c = 1 := by omega
    rw [hT, hc_eq] at hQ2; have := Nat.le_of_dvd (by norm_num) hQ2; omega
  · have hT12 := c88_effT12_prod_le_six (hT ▸ hTdvd) (by omega)
    have hlt := hlt_of_bd 10 (6 * 4 ^ 3) (hT ▸ le_trans hprod (Nat.mul_le_mul_right _ hT12)) (by norm_num); omega
  · have h6 : 6 ∣ n := hT ▸ hTdvd
    have hT1 : c87_effT (n - 1) = 1 := c87_effT_eq_one_of_coprime_six (by omega) (by omega)
    have hQ1eq : c87_effQ (n - 1) = n - 1 := by have := c87_effT_mul_effQ (n - 1); rw [hT1, one_mul] at this; exact this
    have hc_le : c * (6 - c) ≤ 8 := by rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl <;> norm_num
    have := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (hT ▸ hQ1); omega
  · have h8 : 8 ∣ n := hT ▸ hTdvd
    have hT12 := c88_effT12_prod_le_six (dvd_trans (by norm_num) h8) (by omega)
    have hlt := hlt_of_bd 20 (6 * 8 ^ 3) (hT ▸ le_trans hprod (Nat.mul_le_mul_right _ hT12)) (by norm_num)
    rcases h8 with ⟨k, rfl⟩; omega
  · have h12 : 12 ∣ n := hT ▸ hTdvd
    have hT12 := c88_effT12_prod_le_two h12 (by omega)
    have hlt := hlt_of_bd 21 (2 * 12 ^ 3) (hT ▸ le_trans hprod (Nat.mul_le_mul_right _ hT12)) (by norm_num)
    rcases h12 with ⟨k, rfl⟩; omega
  · have h16 : 16 ∣ n := hT ▸ hTdvd
    have hT12 := c88_effT12_prod_le_six (dvd_trans (by norm_num) h16) (by omega)
    have hlt := hlt_of_bd 52 (6 * 16 ^ 3) (hT ▸ le_trans hprod (Nat.mul_le_mul_right _ hT12)) (by norm_num)
    rcases h16 with ⟨k, rfl⟩; rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · omega
    · exact absurd (by norm_num : 32 ∣ 16 * 2) h32
    · omega
  · have h24 : 24 ∣ n := hT ▸ hTdvd
    have hT12 := c88_effT12_prod_le_two (dvd_trans (by norm_num) h24) (by omega)
    have hlt := hlt_of_bd 55 (2 * 24 ^ 3) (hT ▸ le_trans hprod (Nat.mul_le_mul_right _ hT12)) (by norm_num)
    rcases h24 with ⟨k, rfl⟩; omega
  · have h48 : 48 ∣ n := hT ▸ hTdvd
    have hT12 := c88_effT12_prod_le_two (dvd_trans (by norm_num) h48) (by omega)
    have hlt := hlt_of_bd 151 (2 * 48 ^ 3) (hT ▸ le_trans hprod (Nat.mul_le_mul_right _ hT12)) (by norm_num)
    rcases h48 with ⟨k, rfl⟩; rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · omega
    · exact absurd (by norm_num : 32 ∣ 48 * 2) h32
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num, by simpa using hT⟩)))

private lemma c89_erdos699_i3_not_dvd_32 {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (h32 : ¬ 32 ∣ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  have hno' : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j) :=
    fun q hq hq3 hd => hno ⟨q, hq, hq3, hd⟩
  rcases c89_i3_not_dvd_32_candidates hj hn h32 hno' with rfl | rfl | rfl | rfl | ⟨rfl, hT⟩
  · exact hno (c88_erdos699_i3_n12_n24 (Or.inl rfl) hj hn)
  · exact hno (c87_erdos699_i3_n16 j hj hn)
  · exact hno (c88_erdos699_i3_n12_n24 (Or.inr rfl) hj hn)
  · exact hno (c89_erdos699_i3_n48 hj hn)
  · obtain ⟨c, hc1, h2c, _, _, hQ2, _, _⟩ := c89_i3_Q12_dvd_T0_cubic hj hn hno'
    have h71 : 71 ∣ c87_effQ (144 - 2) := c89_prime_ge_five_dvd_effQ (by norm_num) (by norm_num) (by norm_num)
    have h71_dvd : 71 ∣ c * (48 - c) * (48 - 2 * c) := hT ▸ dvd_trans h71 hQ2
    have hp71 : Nat.Prime 71 := by norm_num
    rcases hp71.dvd_mul.mp h71_dvd with h1 | h3
    · rcases hp71.dvd_mul.mp h1 with h1a | h1b
      · have := Nat.le_of_dvd (by omega) h1a; omega
      · have := Nat.le_of_dvd (by omega) h1b; omega
    · have := Nat.le_of_dvd (by omega) h3; omega

private lemma c90_i3_effT_quad_bound {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j)) :
    4 * (n - 1) ≤ 3 * (c87_effT n) ^ 2 ∧ (3 ∣ n → 4 * (n - 1) ≤ (c87_effT n) ^ 2) := by
  have h32 : 32 ∣ n := by
    by_contra h32
    obtain ⟨p, hp, hp3, hd⟩ := c89_erdos699_i3_not_dvd_32 hj hn h32
    exact hno p hp hp3 hd
  obtain ⟨c, hc1, h2c, _, hQ1_dvd, _, _, _⟩ := c89_i3_Q12_dvd_T0_cubic hj hn hno
  have hpos : 0 < c * (c87_effT n - c) := Nat.mul_pos (by omega) (by omega)
  have hQ1_le : c87_effQ (n - 1) ≤ c * (c87_effT n - c) := Nat.le_of_dvd hpos hQ1_dvd
  have hquad_id : 4 * (c * (c87_effT n - c)) + (c87_effT n - 2 * c) ^ 2 = (c87_effT n) ^ 2 := by
    zify [show c ≤ c87_effT n by omega, show 2 * c ≤ c87_effT n by omega]
    ring
  have hquad : 4 * (c * (c87_effT n - c)) ≤ (c87_effT n) ^ 2 := by omega
  have hT1Q1 := c87_effT_mul_effQ (n - 1)
  have hodd : ¬ 2 ∣ n - 1 := by omega
  have hv2 : (n - 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd
  have hT1_cases := c87_effT_cases (n - 1)
  simp only [hv2, pow_zero, mul_one] at hT1_cases
  constructor
  · rcases hT1_cases with h1 | h3
    · rw [h1, one_mul] at hT1Q1; omega
    · rw [h3] at hT1Q1; omega
  · intro h3n
    have hnot3 : ¬ 3 ∣ n - 1 := by omega
    have hT1 : c87_effT (n - 1) = 1 := by
      rcases hT1_cases with h1 | h3
      · exact h1
      · exfalso; apply hnot3; rw [h3] at hT1Q1; exact ⟨c87_effQ (n - 1), hT1Q1.symm⟩
    rw [hT1, one_mul] at hT1Q1
    omega

private lemma c90_erdos699_i3_of_bound_effT {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hbd : 3 * (c87_effT n) ^ 2 < 4 * (n - 1)) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  have hno' : ∀ q, Nat.Prime q → 3 ≤ q → ¬ q ∣ (n.choose 3).gcd (n.choose j) := fun q hq hq3 hd =>
    hno ⟨q, hq, hq3, hd⟩
  have ⟨h1, _⟩ := c90_i3_effT_quad_bound hj hn hno'
  omega

private lemma c92_dvd_mul_split {Q a b : ℕ} (hQ : 0 < Q) (hd : Q ∣ a * b) :
    ∃ u v, u * v = Q ∧ u ∣ a ∧ v ∣ b := by
  refine ⟨Q.gcd a, Q / Q.gcd a, Nat.mul_div_cancel' (Nat.gcd_dvd_left Q a),
    Nat.gcd_dvd_right Q a, ?_⟩
  have hgpos : 0 < Q.gcd a := Nat.gcd_pos_of_pos_left a hQ
  have hcop : Nat.Coprime (Q / Q.gcd a) (a / Q.gcd a) := Nat.coprime_div_gcd_div_gcd hgpos
  have h1 : Q.gcd a * (Q / Q.gcd a) ∣ Q.gcd a * ((a / Q.gcd a) * b) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left Q a), ← mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right Q a)]
    exact hd
  exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hgpos h1)

private lemma c92_erdos699_i3_n32 {j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ 32) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ ((32 : ℕ).choose 3).gcd ((32 : ℕ).choose j) := by
  have hdec : ∀ k ∈ Finset.Icc 4 15,
      ∃ p ∈ Finset.Icc 3 32, Nat.Prime p ∧ p ∣ ((32 : ℕ).choose 3).gcd ((32 : ℕ).choose k) := by
    decide
  rcases hdec j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨p, hpI, hp, hd⟩
  exact ⟨p, hp, (Finset.mem_Icc.mp hpI).1, hd⟩

private lemma c92_i3_Q1_dvd_j_mul_pred {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ (n.choose 3).gcd (n.choose j)) :
    c87_effQ (n - 1) ∣ j * (j - 1) := by
  apply c87_dvd_of_prime_pow_dvd (Nat.ne_of_gt (c87_effQ_pos (n - 1) (by omega)))
    (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))
  intro p e hp he hpe
  have hmod : j % p ^ e ≤ 1 := c87_effQ_prime_pow_mod_le hj hn (by omega) hno hp he hpe
  rcases Nat.eq_zero_or_pos (j % p ^ e) with h0 | hpos
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) (j - 1)
  · have h1 : j % p ^ e = 1 := le_antisymm hmod hpos
    apply dvd_mul_of_dvd_right
    have hdiv : j = p ^ e * (j / p ^ e) + j % p ^ e := (Nat.div_add_mod j (p ^ e)).symm
    rw [h1] at hdiv
    exact ⟨j / p ^ e, by omega⟩

private lemma c92_three_dvd_bucket_x_dvd {n j d : ℕ} (hj : 1 ≤ j) (hn : 2 ≤ n)
    (hdn : d ∣ n - 2) (hdj : d ∣ j) (hcop : Nat.Coprime d (n - 1))
    (hQ1 : n - 1 ∣ j * (j - 1)) : d ^ 2 * (n - 1) ∣ j * (n - 2 + j) := by
  have hd2 : d ^ 2 ∣ j * (n - 2 + j) := by
    rw [sq]; exact mul_dvd_mul hdj (dvd_add hdn hdj)
  have hQ : n - 1 ∣ j * (n - 2 + j) := by
    have hid : j * (n - 2 + j) = j * (j - 1) + j * (n - 1) := by
      zify [hj, hn, show 1 ≤ n by omega]; ring
    rw [hid]
    exact dvd_add hQ1 (dvd_mul_left (n - 1) j)
  exact (hcop.pow_left 2).mul_dvd_of_dvd_of_dvd hd2 hQ

private lemma c92_three_dvd_bucket_y_dvd {n j d : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n)
    (hdn : d ∣ n - 2) (hdj : d ∣ j - 1) (hcop : Nat.Coprime d (n - 1))
    (hQ1 : n - 1 ∣ j * (j - 1)) : d ^ 2 * (n - 1) ∣ (j - 1) * (n - 1 - j) := by
  have hsub : n - 1 - j = (n - 2) - (j - 1) := by omega
  have hd2 : d ^ 2 ∣ (j - 1) * (n - 1 - j) := by
    rw [sq, hsub]; exact mul_dvd_mul hdj (Nat.dvd_sub hdn hdj)
  have hQ : n - 1 ∣ (j - 1) * (n - 1 - j) := by
    have hid : (j - 1) * (n - 1 - j) + j * (j - 1) = (j - 1) * (n - 1) := by
      zify [hj, show 1 ≤ n by omega, show j ≤ n - 1 by omega]; ring
    exact (Nat.dvd_add_left hQ1).mp (hid ▸ dvd_mul_left (n - 1) (j - 1))
  exact (hcop.pow_left 2).mul_dvd_of_dvd_of_dvd hd2 hQ

private lemma c92_three_dvd_bucket_z_dvd {n j d : ℕ} (hj : 2 ≤ j) (hn : 2 * j + 2 ≤ n)
    (hdn : d ∣ n - 2) (hdj : d ∣ j - 2) (hcop : Nat.Coprime d (n - 1))
    (hQ1 : n - 1 ∣ j * (j - 1)) : d ^ 2 * (n - 1) ∣ (2 * n - 2 - j) * (n - j) := by
  have hsub1 : n - j = (n - 2) - (j - 2) := by omega
  have hsub2 : 2 * n - 2 - j = 2 * (n - 2) - (j - 2) := by omega
  have hd2 : d ^ 2 ∣ (2 * n - 2 - j) * (n - j) := by
    rw [sq, hsub1, hsub2]
    exact mul_dvd_mul (Nat.dvd_sub (dvd_mul_of_dvd_right hdn 2) hdj) (Nat.dvd_sub hdn hdj)
  have hQ : n - 1 ∣ (2 * n - 2 - j) * (n - j) := by
    have hid : (2 * n - 2 - j) * (n - j) = (n - 1) * (2 * n - 3 * j) + j * (j - 1) := by
      zify [show 1 ≤ j by omega, show 1 ≤ n by omega, show 2 ≤ 2 * n by omega,
            show j ≤ 2 * n - 2 by omega, show j ≤ n by omega, show 3 * j ≤ 2 * n by omega]
      ring
    rw [hid]
    exact dvd_add (dvd_mul_right (n - 1) (2 * n - 3 * j)) hQ1
  exact (hcop.pow_left 2).mul_dvd_of_dvd_of_dvd hd2 hQ

private lemma c92_three_dvd_two_bucket_xy_false {n j x y : ℕ}
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) (hxy : 2 * x * y = n - 2)
    (hx : x ^ 2 * (n - 1) ∣ j * (n - 2 + j))
    (hy : y ^ 2 * (n - 1) ∣ (j - 1) * (n - 1 - j)) : False := by
  have h1 : x ^ 2 * (n - 1) ≤ j * (n - 2 + j) :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hx
  have h2 : y ^ 2 * (n - 1) ≤ (j - 1) * (n - 1 - j) :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hy
  have hmul : 16 * (x ^ 2 * (n - 1)) * (y ^ 2 * (n - 1)) ≤
      (4 * j * (n - 2 + j)) * (4 * (j - 1) * (n - 1 - j)) := by
    have h12 := Nat.mul_le_mul h1 h2
    calc 16 * (x ^ 2 * (n - 1)) * (y ^ 2 * (n - 1))
        = 16 * ((x ^ 2 * (n - 1)) * (y ^ 2 * (n - 1))) := by ring
      _ ≤ 16 * ((j * (n - 2 + j)) * ((j - 1) * (n - 1 - j))) :=
          Nat.mul_le_mul_left 16 h12
      _ = (4 * j * (n - 2 + j)) * (4 * (j - 1) * (n - 1 - j)) := by ring
  have hb1 : 4 * j * (n - 2 + j) ≤ 3 * (n - 2) ^ 2 := by
    have h2j : 2 * j ≤ n - 2 := by omega
    have h3 : 2 * (n - 2 + j) ≤ 3 * (n - 2) := by omega
    calc 4 * j * (n - 2 + j) = (2 * j) * (2 * (n - 2 + j)) := by ring
      _ ≤ (n - 2) * (3 * (n - 2)) := Nat.mul_le_mul h2j h3
      _ = 3 * (n - 2) ^ 2 := by ring
  have hb2 : 4 * (j - 1) * (n - 1 - j) ≤ (n - 2) ^ 2 := by
    zify [show 1 ≤ j by omega, show 1 ≤ n by omega, show j ≤ n - 1 by omega, show 2 ≤ n by omega]
    nlinarith only [sq_nonneg (((j : ℤ) - 1) - (n - 1 - j))]
  have hcomb : (n - 2) ^ 2 * (4 * (n - 1) ^ 2) ≤ (n - 2) ^ 2 * (3 * (n - 2) ^ 2) := by
    calc (n - 2) ^ 2 * (4 * (n - 1) ^ 2)
        = 4 * (2 * x * y) ^ 2 * (n - 1) ^ 2 := by rw [hxy]; ring
      _ = 16 * (x ^ 2 * (n - 1)) * (y ^ 2 * (n - 1)) := by ring
      _ ≤ (4 * j * (n - 2 + j)) * (4 * (j - 1) * (n - 1 - j)) := hmul
      _ ≤ (3 * (n - 2) ^ 2) * (n - 2) ^ 2 := Nat.mul_le_mul hb1 hb2
      _ = (n - 2) ^ 2 * (3 * (n - 2) ^ 2) := by ring
  have hpos : 0 < (n - 2) ^ 2 := pow_pos (by omega) 2
  have hred : 4 * (n - 1) ^ 2 ≤ 3 * (n - 2) ^ 2 := Nat.le_of_mul_le_mul_left hcomb hpos
  have hle : (n - 2) ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

private lemma c93_odd_sq_mod_eight {k : ℕ} (hk : Odd k) : k ^ 2 % 8 = 1 := by
  rcases hk with ⟨m, rfl⟩
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h : (2 * (t + t) + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by ring
    omega
  · have h : (2 * (2 * t + 1) + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by ring
    omega

private lemma c93_ABC_linear_identities {n j x y z A B C : ℕ}
    (h4n : 4 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1 : n - 1 ∣ j * (j - 1))
    (hA : A * x ^ 2 * (n - 1) = j * (n - 2 + j))
    (hB : B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j))
    (hC : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j)) :
    let q := j * (j - 1) / (n - 1)
    2 ∣ q ∧ A * x ^ 2 = j + q ∧ B * y ^ 2 = j - 1 - q ∧ C * z ^ 2 = 2 * n - 3 * j + q ∧
    A * x ^ 2 + B * y ^ 2 = 2 * j - 1 ∧ B * y ^ 2 + C * z ^ 2 = 2 * n - 2 * j - 1 ∧
    A * x ^ 2 + 2 * (B * y ^ 2) + C * z ^ 2 = 2 * (n - 1) ∧ A * x ^ 2 + 2 * (n - 2 * j) = C * z ^ 2 := by
  intro q
  rcases h4n with ⟨m4, hm4⟩
  have hq_mul : q * (n - 1) = j * (j - 1) := Nat.div_mul_cancel hQ1
  have hq2 : 2 ∣ q := by
    have hev : 2 ∣ j * (j - 1) := by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
    have hcop : Nat.Coprime 2 (n - 1) := by
      rw [Nat.coprime_two_left]; exact ⟨2 * m4 - 1, by omega⟩
    exact hcop.dvd_of_dvd_mul_right (hq_mul ▸ hev)
  have hAx : A * x ^ 2 = j + q := Nat.eq_of_mul_eq_mul_right (by omega) <|
    calc A * x ^ 2 * (n - 1) = j * (n - 2 + j) := hA
      _ = j * (n - 1) + j * (j - 1) := by
        zify [show 1 ≤ j by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
      _ = j * (n - 1) + q * (n - 1) := by rw [hq_mul]
      _ = (j + q) * (n - 1) := by ring
  have hBy_add : B * y ^ 2 + q = j - 1 := Nat.eq_of_mul_eq_mul_right (by omega) <|
    calc (B * y ^ 2 + q) * (n - 1) = B * y ^ 2 * (n - 1) + q * (n - 1) := by ring
      _ = (j - 1) * (n - 1 - j) + j * (j - 1) := by rw [hB, hq_mul]
      _ = (j - 1) * (n - 1) := by
        zify [show 1 ≤ j by omega, show 1 ≤ n by omega, show j ≤ n - 1 by omega]; ring
  have hCz : C * z ^ 2 = 2 * n - 3 * j + q := Nat.eq_of_mul_eq_mul_right (by omega) <|
    calc C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j) := hC
      _ = (2 * n - 3 * j) * (n - 1) + j * (j - 1) := by
        zify [show 1 ≤ j by omega, show 1 ≤ n by omega, show 2 ≤ 2 * n by omega,
              show j ≤ 2 * n - 2 by omega, show j ≤ n by omega, show 3 * j ≤ 2 * n by omega]; ring
      _ = (2 * n - 3 * j) * (n - 1) + q * (n - 1) := by rw [hq_mul]
      _ = (2 * n - 3 * j + q) * (n - 1) := by ring
  exact ⟨hq2, hAx, by omega, hCz, by omega, by omega, by omega, by omega⟩

private lemma c94_ABC_mod8_bounds {n j x y z A B C : ℕ}
    (h4n : 4 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1 : n - 1 ∣ j * (j - 1))
    (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (hA : A * x ^ 2 * (n - 1) = j * (n - 2 + j))
    (hB : B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j))
    (hC : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j)) :
    (A + 2 * B + C) % 8 = 6 ∧ A % 2 = C % 2 ∧ B % 2 ≠ A % 2 ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ C := by
  have h2n3j : 0 < 2 * n - 3 * j := by omega
  have hlin := c93_ABC_linear_identities h4n hj hn hQ1 hA hB hC
  dsimp only at hlin
  obtain ⟨h2q, hAx, hBy, hCz, _, _, hsum, _⟩ := hlin
  have hq_lt : j * (j - 1) / (n - 1) < j - 1 := by
    by_contra hge
    have h1 : (j - 1) * (n - 1) ≤ (j * (j - 1) / (n - 1)) * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) (by omega)
    rw [Nat.div_mul_cancel hQ1] at h1
    have h2 : j * (j - 1) < (n - 1) * (j - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    linarith
  have hx8 := c93_odd_sq_mod_eight hx
  have hy8 := c93_odd_sq_mod_eight hy
  have hz8 := c93_odd_sq_mod_eight hz
  have hmod8 : (A + 2 * B + C) % 8 = 6 := by
    have hAx8 : (A * x ^ 2) % 8 = A % 8 := by rw [Nat.mul_mod, hx8, mul_one, Nat.mod_mod]
    have hBy8 : (2 * (B * y ^ 2)) % 8 = (2 * B) % 8 := by
      rw [Nat.mul_mod, Nat.mul_mod B, hy8, mul_one, Nat.mod_mod, ← Nat.mul_mod]
    have hCz8 : (C * z ^ 2) % 8 = C % 8 := by rw [Nat.mul_mod, hz8, mul_one, Nat.mod_mod]
    have h1 : (A * x ^ 2 + 2 * (B * y ^ 2) + C * z ^ 2) % 8 = (2 * (n - 1)) % 8 := congrArg (· % 8) hsum
    rcases h4n with ⟨t, rfl⟩
    omega
  rcases h2q with ⟨m, hm⟩
  have hA2 : A % 2 = j % 2 := by
    have h1 := congrArg (· % 2) hAx
    rw [hm, Nat.mul_mod, show x ^ 2 % 2 = 1 by omega] at h1
    omega
  have hB2 : B % 2 = (j - 1) % 2 := by
    have h1 := congrArg (· % 2) hBy
    rw [hm, Nat.mul_mod, show y ^ 2 % 2 = 1 by omega] at h1
    omega
  have hA1 : 1 ≤ A := Nat.pos_of_ne_zero fun hA0 => by
    rw [hA0, zero_mul] at hAx
    exact absurd hAx.symm (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by omega : 0 < j) (Nat.le_add_right _ _)))
  have hB1 : 1 ≤ B := Nat.pos_of_ne_zero fun hB0 => by
    rw [hB0, zero_mul] at hBy
    exact absurd hBy.symm (Nat.ne_of_gt (Nat.sub_pos_of_lt hq_lt))
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero fun hC0 => by
    rw [hC0, zero_mul] at hCz
    exact absurd hCz.symm (Nat.ne_of_gt (Nat.lt_of_lt_of_le h2n3j (Nat.le_add_right _ _)))
  have hAC2 : A % 2 = C % 2 := by
    clear hA hB hC hAx hBy hCz hsum hm hq_lt hA1 hB1 hC1 h2n3j
    omega
  have hBA2 : B % 2 ≠ A % 2 := by
    clear hA hB hC hAx hBy hCz hsum hm hq_lt hA1 hB1 hC1 h2n3j hmod8 hAC2
    omega
  exact ⟨hmod8, hAC2, hBA2, hA1, hB1, hC1⟩

private lemma c94_ABC_amgm_bounds {n j x y z A B C : ℕ}
    (h4n : 4 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1 : n - 1 ∣ j * (j - 1))
    (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (hxyz : 2 * x * y * z = n - 2)
    (hA : A * x ^ 2 * (n - 1) = j * (n - 2 + j))
    (hB : B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j))
    (hC : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j)) :
    A * B < z ^ 2 ∧ B * C < x ^ 2 := by
  obtain ⟨_, hAC2, hBA2, _, _, _⟩ := c94_ABC_mod8_bounds h4n hj hn hQ1 hx hy hz hA hB hC
  have hamgm : ∀ a b : ℕ, 4 * (a * b) ≤ (a + b) ^ 2 := fun a b => by
    zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hxpos : 0 < x := by rcases hx with ⟨k, rfl⟩; omega
  have hypos : 0 < y := by rcases hy with ⟨k, rfl⟩; omega
  have hzpos : 0 < z := by rcases hz with ⟨k, rfl⟩; omega
  have hn1pos : 0 < n - 1 := by omega
  have hAB_le : A * B ≤ z ^ 2 := by
    have hsum1 : j * (j - 1) + (n - 2 + j) * (n - 1 - j) = (n - 1) * (n - 2) := by
      zify [show 1 ≤ j by omega, show 2 ≤ n by omega, show 1 ≤ n by omega, show j ≤ n - 1 by omega]; ring
    have hprod : A * B * ((x * y) ^ 2 * (n - 1) ^ 2) = j * (j - 1) * ((n - 2 + j) * (n - 1 - j)) := by
      have hmul := congrArg₂ (· * ·) hA hB
      linarith [show A * B * ((x * y) ^ 2 * (n - 1) ^ 2) = A * x ^ 2 * (n - 1) * (B * y ^ 2 * (n - 1)) by ring,
                show j * (j - 1) * ((n - 2 + j) * (n - 1 - j)) = j * (n - 2 + j) * ((j - 1) * (n - 1 - j)) by ring]
    have hle := hamgm (j * (j - 1)) ((n - 2 + j) * (n - 1 - j))
    rw [hsum1, ← hprod, ← hxyz] at hle
    have hle' : A * B * (4 * ((x * y) ^ 2 * (n - 1) ^ 2)) ≤ z ^ 2 * (4 * ((x * y) ^ 2 * (n - 1) ^ 2)) := by
      calc A * B * (4 * ((x * y) ^ 2 * (n - 1) ^ 2))
          = 4 * (A * B * ((x * y) ^ 2 * (n - 1) ^ 2)) := by ring
        _ ≤ ((n - 1) * (2 * x * y * z)) ^ 2 := hle
        _ = z ^ 2 * (4 * ((x * y) ^ 2 * (n - 1) ^ 2)) := by ring
    exact Nat.le_of_mul_le_mul_right hle' (by positivity)
  have hBC_le : B * C ≤ x ^ 2 := by
    have hsum2 : (n - 1 - j) * (n - j) + (j - 1) * (2 * n - 2 - j) = (n - 1) * (n - 2) := by
      zify [show 1 ≤ j by omega, show 2 ≤ n by omega, show 1 ≤ n by omega, show j ≤ n - 1 by omega,
            show j ≤ n by omega, show 2 ≤ 2 * n by omega, show j ≤ 2 * n - 2 by omega]; ring
    have hprod : B * C * ((y * z) ^ 2 * (n - 1) ^ 2) = (n - 1 - j) * (n - j) * ((j - 1) * (2 * n - 2 - j)) := by
      have hmul := congrArg₂ (· * ·) hB hC
      linarith [show B * C * ((y * z) ^ 2 * (n - 1) ^ 2) = B * y ^ 2 * (n - 1) * (C * z ^ 2 * (n - 1)) by ring,
                show (n - 1 - j) * (n - j) * ((j - 1) * (2 * n - 2 - j)) = (j - 1) * (n - 1 - j) * ((2 * n - 2 - j) * (n - j)) by ring]
    have hle := hamgm ((n - 1 - j) * (n - j)) ((j - 1) * (2 * n - 2 - j))
    rw [hsum2, ← hprod, ← hxyz] at hle
    have hle' : B * C * (4 * ((y * z) ^ 2 * (n - 1) ^ 2)) ≤ x ^ 2 * (4 * ((y * z) ^ 2 * (n - 1) ^ 2)) := by
      calc B * C * (4 * ((y * z) ^ 2 * (n - 1) ^ 2))
          = 4 * (B * C * ((y * z) ^ 2 * (n - 1) ^ 2)) := by ring
        _ ≤ ((n - 1) * (2 * x * y * z)) ^ 2 := hle
        _ = x ^ 2 * (4 * ((y * z) ^ 2 * (n - 1) ^ 2)) := by ring
    exact Nat.le_of_mul_le_mul_right hle' (by positivity)
  have hx8 := c93_odd_sq_mod_eight hx
  have hz8 := c93_odd_sq_mod_eight hz
  have hAB_even : (A * B) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one A with hA0 | hA1
    · rw [hA0, zero_mul]; rfl
    · have hB0 : B % 2 = 0 := by omega
      rw [hB0, mul_zero]; rfl
  have hBC_even : (B * C) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one B with hB0 | hB1
    · rw [hB0, zero_mul]; rfl
    · have hC0 : C % 2 = 0 := by omega
      rw [hC0, mul_zero]; rfl
  exact ⟨lt_of_le_of_ne hAB_le (by omega), lt_of_le_of_ne hBC_le (by omega)⟩

private lemma c94_ABC_cross_divisibility {n j x y z A B C : ℕ}
    (h4n : 4 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1 : n - 1 ∣ j * (j - 1))
    (hx : Odd x) (hy : Odd y) (_hz : Odd z)
    (hxn : x ∣ n - 2) (hyn : y ∣ n - 2) (hzn : z ∣ n - 2)
    (hxj : x ∣ j) (hyj : y ∣ j - 1) (hzj : z ∣ j - 2)
    (hA : A * x ^ 2 * (n - 1) = j * (n - 2 + j))
    (hB : B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j))
    (hC : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j)) :
    2 * x * y ∣ j * (j - 1) / (n - 1) ∧ y ∣ A * x ^ 2 - 1 ∧ y ∣ C * z ^ 2 - 1 ∧
      ∃ k, 1 ≤ k ∧ B * y ^ 2 + 1 = k * x * z ∧ A * x ^ 2 + 2 * k * x * z + C * z ^ 2 = 2 * n := by
  have hlin := c93_ABC_linear_identities h4n hj hn hQ1 hA hB hC
  dsimp only at hlin
  obtain ⟨h2q, hAx, hBy, hCz, _, _, hsum, _⟩ := hlin
  generalize hqdef : j * (j - 1) / (n - 1) = q at h2q hAx hBy hCz ⊢
  have hq_mul : q * (n - 1) = j * (j - 1) := by rw [← hqdef]; exact Nat.div_mul_cancel hQ1
  have hq_lt : q < j - 1 := by
    by_contra hge
    have h1 : (j - 1) * (n - 1) ≤ q * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    rw [hq_mul] at h1
    have h2 : j * (j - 1) < (n - 1) * (j - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    linarith
  have hcop_n1 : ∀ d, d ∣ n - 2 → Nat.Coprime d (n - 1) := fun d hd => by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h3 : Nat.gcd d (n - 1) ∣ (n - 1) - (n - 2) :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) hd)
    rw [show (n - 1) - (n - 2) = 1 by omega] at h3; exact Nat.eq_one_of_dvd_one h3
  have hxq : x ∣ q := (hcop_n1 x hxn).dvd_of_dvd_mul_right (hq_mul ▸ dvd_mul_of_dvd_left hxj (j - 1))
  have hyq : y ∣ q := (hcop_n1 y hyn).dvd_of_dvd_mul_right (hq_mul ▸ dvd_mul_of_dvd_right hyj j)
  have hcop2x : Nat.Coprime 2 x := Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hx with ⟨k, rfl⟩; omega)
  have hcop2y : Nat.Coprime 2 y := Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hy with ⟨k, rfl⟩; omega)
  have hcopxy : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h3 : Nat.gcd x y ∣ j - (j - 1) :=
      Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left _ _) hxj) (dvd_trans (Nat.gcd_dvd_right _ _) hyj)
    rw [show j - (j - 1) = 1 by omega] at h3; exact Nat.eq_one_of_dvd_one h3
  have h2xy_q : 2 * x * y ∣ q :=
    (hcop2y.mul_left hcopxy).mul_dvd_of_dvd_of_dvd (hcop2x.mul_dvd_of_dvd_of_dvd h2q hxq) hyq
  have hyA : y ∣ A * x ^ 2 - 1 := by
    rw [hAx, show j + q - 1 = (j - 1) + q by omega]; exact dvd_add hyj hyq
  have hyC : y ∣ C * z ^ 2 - 1 := by
    have hsumC : (C * z ^ 2 - 1) + 3 * (j - 1) = 2 * (n - 2) + q := by rw [hCz]; omega
    have hd1 : y ∣ (C * z ^ 2 - 1) + 3 * (j - 1) := hsumC ▸ dvd_add (dvd_mul_of_dvd_right hyn 2) hyq
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hyj 3)).mp hd1
  have hcopxz : Nat.Coprime x z := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h3 : Nat.gcd x z ∣ j - (j - 2) :=
      Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left _ _) hxj) (dvd_trans (Nat.gcd_dvd_right _ _) hzj)
    rw [show j - (j - 2) = 2 by omega] at h3
    have hle : Nat.gcd x z ≤ 2 := Nat.le_of_dvd (by omega) h3
    have hne2 : Nat.gcd x z ≠ 2 := fun h2e => by
      have : 2 ∣ x := h2e ▸ Nat.gcd_dvd_left x z; rcases hx with ⟨k, rfl⟩; omega
    have hpos : 0 < Nat.gcd x z := Nat.gcd_pos_of_pos_left z (by rcases hx with ⟨k, rfl⟩; omega)
    omega
  have hzq : z ∣ j - q := by
    have hqz : (q : ℤ) * ((n : ℤ) - 1) = (j : ℤ) * ((j : ℤ) - 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ j by omega] at hq_mul; exact hq_mul
    have hmulz : (j - q) * (n - 1) = j * ((n - 2) - (j - 2)) := by
      zify [show q ≤ j by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 2 ≤ j by omega,
            show j - 2 ≤ n - 2 by omega]
      have : ((j : ℤ) - q) * (n - 1) = j * (n - 1) - q * (n - 1) := by ring
      rw [this, hqz]; ring
    exact (hcop_n1 z hzn).dvd_of_dvd_mul_right (hmulz ▸ dvd_mul_of_dvd_right (Nat.dvd_sub hzn hzj) j)
  have hxz_jq : x * z ∣ B * y ^ 2 + 1 := by
    rw [hBy, show j - 1 - q + 1 = j - q by omega]
    exact hcopxz.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hxj hxq) hzq
  rcases hxz_jq with ⟨k, hk⟩
  have hkz : B * y ^ 2 + 1 = k * x * z := by rw [hk]; ring
  have hkpos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk; omega
  have htot : A * x ^ 2 + 2 * k * x * z + C * z ^ 2 = 2 * n := by
    have h2k : 2 * k * x * z = 2 * (B * y ^ 2) + 2 := by
      calc 2 * k * x * z = 2 * (k * x * z) := by ring
        _ = 2 * (B * y ^ 2 + 1) := by rw [← hkz]
        _ = 2 * (B * y ^ 2) + 2 := by ring
    omega
  exact ⟨h2xy_q, hyA, hyC, k, hkpos, hkz, htot⟩

private lemma c94_three_dvd_two_bucket_yz_false {n j y z : ℕ}
    (h4n : 4 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1 : n - 1 ∣ j * (j - 1))
    (hy : Odd y) (hz : Odd z) (hyz : 2 * y * z = n - 2)
    (hy_dvd : y ^ 2 * (n - 1) ∣ (j - 1) * (n - 1 - j))
    (hz_dvd : z ^ 2 * (n - 1) ∣ (2 * n - 2 - j) * (n - j)) : False := by
  have hx_dvd : 1 ^ 2 * (n - 1) ∣ j * (n - 2 + j) :=
    c92_three_dvd_bucket_x_dvd (by omega) (by omega) (one_dvd _) (one_dvd _) (Nat.coprime_one_left _) hQ1
  rcases hx_dvd with ⟨A, hA⟩
  rcases hy_dvd with ⟨B, hB⟩
  rcases hz_dvd with ⟨C, hC⟩
  have hA' : A * 1 ^ 2 * (n - 1) = j * (n - 2 + j) := by linarith
  have hB' : B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j) := by linarith
  have hC' : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j) := by linarith
  obtain ⟨_, _, _, _, hB1, hC1⟩ := c94_ABC_mod8_bounds h4n hj hn hQ1 odd_one hy hz hA' hB' hC'
  obtain ⟨_, hBC⟩ := c94_ABC_amgm_bounds h4n hj hn hQ1 odd_one hy hz (by linarith) hA' hB' hC'
  nlinarith

private lemma c94_three_dvd_two_bucket_xz_false {n j x z : ℕ}
    (h4n : 4 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1 : n - 1 ∣ j * (j - 1))
    (hx : Odd x) (hz : Odd z) (hxz : 2 * x * z = n - 2)
    (hxj : x ∣ j) (hzj : z ∣ j - 2)
    (hx_dvd : x ^ 2 * (n - 1) ∣ j * (n - 2 + j))
    (hz_dvd : z ^ 2 * (n - 1) ∣ (2 * n - 2 - j) * (n - j)) : False := by
  have hxz_ge : j ≤ x * z := by
    have h2 : 2 * (x * z) = n - 2 := by rw [← mul_assoc]; exact hxz
    omega
  have hy_dvd : 1 ^ 2 * (n - 1) ∣ (j - 1) * (n - 1 - j) :=
    c92_three_dvd_bucket_y_dvd (by omega) (by omega) (one_dvd _) (one_dvd _) (Nat.coprime_one_left _) hQ1
  rcases hx_dvd with ⟨A, hA⟩
  rcases hy_dvd with ⟨B, hB⟩
  rcases hz_dvd with ⟨C, hC⟩
  have hA' : A * x ^ 2 * (n - 1) = j * (n - 2 + j) := by linarith
  have hB' : B * 1 ^ 2 * (n - 1) = (j - 1) * (n - 1 - j) := by linarith
  have hC' : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j) := by linarith
  have hxn : x ∣ n - 2 := ⟨2 * z, by linarith⟩
  have hzn : z ∣ n - 2 := ⟨2 * x, by linarith⟩
  obtain ⟨_, _, _, k, hk1, hkz, _⟩ :=
    c94_ABC_cross_divisibility h4n hj hn hQ1 hx odd_one hz hxn (one_dvd _) hzn hxj (one_dvd _) hzj hA' hB' hC'
  have hlin := c93_ABC_linear_identities h4n hj hn hQ1 hA' hB' hC'
  dsimp only at hlin
  obtain ⟨_, _, hBy, _, _, _, _, _⟩ := hlin
  have hqpos : 1 ≤ j * (j - 1) / (n - 1) := by
    apply Nat.pos_of_ne_zero
    intro hq0
    have hm := Nat.div_mul_cancel hQ1
    rw [hq0, zero_mul] at hm
    exact absurd hm.symm (Nat.mul_ne_zero (by omega) (by omega))
  have hle : x * z ≤ k * x * z := by
    have : 1 * (x * z) ≤ k * (x * z) := Nat.mul_le_mul_right (x * z) hk1
    linarith
  have hBy' : B = j - 1 - j * (j - 1) / (n - 1) := by simpa using hBy
  have hkz' : B + 1 = k * x * z := by simpa using hkz
  have hB_le : B ≤ j - 1 - 1 := hBy' ▸ Nat.sub_le_sub_left hqpos (j - 1)
  have hlt : B + 1 < j := Nat.lt_of_le_of_lt (Nat.add_le_add_right hB_le 1) (by clear hA hB hC hA' hB' hC' hxn hzn hkz hBy hBy' hkz' hle hB_le hqpos; omega)
  linarith

private lemma c95_four_mul_le_add_sq (u v : ℕ) : 4 * u * v ≤ (u + v) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((u : ℤ) - v)]

private lemma c95_ABC_quad_identity_core {n j q X Y Z : ℕ}
    (hq : q * (n - 1) = j * (j - 1))
    (hX : X = Y + 2 * q + 1)
    (hj : j = Y + q + 1)
    (hsum : X + 2 * Y + Z = 2 * (n - 1)) :
    q * Z = 2 * Y * (Y + 1) + q * (Y + 1) ∧
    X * Z + 1 = X * Y + Y * Z + 3 * Y ^ 2 + 2 * (n - 1) := by
  have hqZ : q * Z = 2 * Y * (Y + 1) + q * (Y + 1) := by
    have h1 : 2 * q * (n - 1) = 2 * j * (j - 1) := by
      calc 2 * q * (n - 1) = 2 * (q * (n - 1)) := by ring
        _ = 2 * (j * (j - 1)) := by rw [hq]
        _ = 2 * j * (j - 1) := by ring
    have hj1 : j - 1 = Y + q := by omega
    have h2 : q * (X + 2 * Y + Z) = 2 * q * (n - 1) := by
      rw [hsum]; ring
    rw [hX] at h2
    rw [hj1, hj] at h1
    nlinarith
  refine ⟨hqZ, ?_⟩
  have h2qZ : 2 * q * Z = 4 * Y * (Y + 1) + 2 * q * (Y + 1) := by
    calc 2 * q * Z = 2 * (q * Z) := by ring
      _ = 2 * (2 * Y * (Y + 1) + q * (Y + 1)) := by rw [hqZ]
      _ = 4 * Y * (Y + 1) + 2 * q * (Y + 1) := by ring
  nlinarith

private lemma c95_dvd_mul_three_split {Q a b c : ℕ} (hQ : 0 < Q) (hd : Q ∣ a * b * c) :
    ∃ x y z, x * y * z = Q ∧ x ∣ a ∧ y ∣ b ∧ z ∣ c := by
  obtain ⟨u, z, huz, hu, hz⟩ := c92_dvd_mul_split hQ hd
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, zero_mul] at huz
    omega
  obtain ⟨x, y, hxy, hx, hy⟩ := c92_dvd_mul_split hu_pos hu
  exact ⟨x, y, z, by rw [hxy, huz], hx, hy, hz⟩

private lemma c95_twelve_dvd_effQ_values {n : ℕ} (h4n : 4 ∣ n) (h3n : 3 ∣ n) (hn : 4 ≤ n) :
    c87_effQ (n - 1) = n - 1 ∧
    2 * c87_effQ (n - 2) = n - 2 ∧
    Odd (c87_effQ (n - 2)) := by
  have h2_nm1 : ¬ 2 ∣ n - 1 := by omega
  have h3_nm1 : ¬ 3 ∣ n - 1 := by omega
  have h9_nm1 : ¬ 9 ∣ n - 1 := by omega
  have hf2_nm1 : (n - 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h2_nm1
  have hf3_nm1 : (n - 1).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h3_nm1
  have hT1 : c87_effT (n - 1) = 1 := by
    unfold c87_effT
    rw [ite_eq_right_iff.mpr (fun h => absurd h h9_nm1), hf2_nm1, hf3_nm1]
    norm_num
  have hQ1 : c87_effQ (n - 1) = n - 1 := by
    unfold c87_effQ
    rw [hT1, Nat.div_one]
  have h2_nm2 : 2 ∣ n - 2 := by omega
  have h4_nm2 : ¬ 4 ∣ n - 2 := by omega
  have h3_nm2 : ¬ 3 ∣ n - 2 := by omega
  have h9_nm2 : ¬ 9 ∣ n - 2 := by omega
  have hf3_nm2 : (n - 2).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h3_nm2
  have hf2_nm2 : (n - 2).factorization 2 = 1 := by
    have hpos : n - 2 ≠ 0 := by omega
    have hge1 : 1 ≤ (n - 2).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp (by rw [pow_one]; exact h2_nm2)
    have hlt2 : ¬ 2 ≤ (n - 2).factorization 2 := by
      intro h2
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mpr h2
      norm_num at this
      exact h4_nm2 this
    omega
  have hT2 : c87_effT (n - 2) = 2 := by
    unfold c87_effT
    rw [ite_eq_right_iff.mpr (fun h => absurd h h9_nm2), hf2_nm2, hf3_nm2]
    norm_num
  have hQ2_mul : 2 * c87_effQ (n - 2) = n - 2 := by
    unfold c87_effQ
    rw [hT2]
    omega
  have hQ2_odd : Odd (c87_effQ (n - 2)) := by
    rw [Nat.odd_iff]
    omega
  exact ⟨hQ1, hQ2_mul, hQ2_odd⟩

private lemma c95_twelve_dvd_two_bucket_elim {n j : ℕ}
    (h4n : 4 ∣ n) (h3n : 3 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ (n.choose 3).gcd (n.choose j)) :
    ¬ (c87_effQ (n - 2) ∣ j * (j - 1)) ∧
    ¬ (c87_effQ (n - 2) ∣ (j - 1) * (j - 2)) ∧
    ¬ (c87_effQ (n - 2) ∣ j * (j - 2)) := by
  obtain ⟨hQ1_eq, hQ2_mul, hQ2_odd⟩ := c95_twelve_dvd_effQ_values h4n h3n (by omega)
  have hQ1 : n - 1 ∣ j * (j - 1) := by
    have := c92_i3_Q1_dvd_j_mul_pred hj hn hno
    rwa [hQ1_eq] at this
  have hQ2_pos : 0 < c87_effQ (n - 2) := by omega
  have hcop_nm2 : Nat.Coprime (n - 2) (n - 1) := by
    have hsucc : n - 1 = (n - 2) + 1 := by omega
    rw [hsucc]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_of_dvd : ∀ d, d ∣ n - 2 → Nat.Coprime d (n - 1) := fun d hd =>
    Nat.Coprime.coprime_dvd_left hd hcop_nm2
  refine ⟨?_, ?_, ?_⟩
  · intro hxy_dvd
    obtain ⟨x, y, hxy, hxj, hyj⟩ := c92_dvd_mul_split hQ2_pos hxy_dvd
    have h2xy : 2 * x * y = n - 2 := by rw [mul_assoc, hxy, hQ2_mul]
    have hxn : x ∣ n - 2 := ⟨2 * y, by linarith⟩
    have hyn : y ∣ n - 2 := ⟨2 * x, by linarith⟩
    have hx2 := c92_three_dvd_bucket_x_dvd (by omega) (by omega) hxn hxj (hcop_of_dvd x hxn) hQ1
    have hy2 := c92_three_dvd_bucket_y_dvd (by omega) (by omega) hyn hyj (hcop_of_dvd y hyn) hQ1
    exact c92_three_dvd_two_bucket_xy_false hj hn h2xy hx2 hy2
  · intro hyz_dvd
    obtain ⟨y, z, hyz, hyj, hzj⟩ := c92_dvd_mul_split hQ2_pos hyz_dvd
    have h2yz : 2 * y * z = n - 2 := by rw [mul_assoc, hyz, hQ2_mul]
    have hodd_yz : Odd (y * z) := by rwa [hyz]
    have hy_odd : Odd y := (Nat.odd_mul.mp hodd_yz).1
    have hz_odd : Odd z := (Nat.odd_mul.mp hodd_yz).2
    have hyn : y ∣ n - 2 := ⟨2 * z, by linarith⟩
    have hzn : z ∣ n - 2 := ⟨2 * y, by linarith⟩
    have hy2 := c92_three_dvd_bucket_y_dvd (by omega) (by omega) hyn hyj (hcop_of_dvd y hyn) hQ1
    have hz2 := c92_three_dvd_bucket_z_dvd (by omega) hn hzn hzj (hcop_of_dvd z hzn) hQ1
    exact c94_three_dvd_two_bucket_yz_false h4n hj hn hQ1 hy_odd hz_odd h2yz hy2 hz2
  · intro hxz_dvd
    obtain ⟨x, z, hxz, hxj, hzj⟩ := c92_dvd_mul_split hQ2_pos hxz_dvd
    have h2xz : 2 * x * z = n - 2 := by rw [mul_assoc, hxz, hQ2_mul]
    have hodd_xz : Odd (x * z) := by rwa [hxz]
    have hx_odd : Odd x := (Nat.odd_mul.mp hodd_xz).1
    have hz_odd : Odd z := (Nat.odd_mul.mp hodd_xz).2
    have hxn : x ∣ n - 2 := ⟨2 * z, by linarith⟩
    have hzn : z ∣ n - 2 := ⟨2 * x, by linarith⟩
    have hx2 := c92_three_dvd_bucket_x_dvd (by omega) (by omega) hxn hxj (hcop_of_dvd x hxn) hQ1
    have hz2 := c92_three_dvd_bucket_z_dvd (by omega) hn hzn hzj (hcop_of_dvd z hzn) hQ1
    exact c94_three_dvd_two_bucket_xz_false h4n hj hn hQ1 hx_odd hz_odd h2xz hxj hzj hx2 hz2

private lemma c95_twelve_dvd_Q2_dvd_j_triple {n j : ℕ}
    (h4n : 4 ∣ n) (h3n : 3 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ (n.choose 3).gcd (n.choose j)) :
    c87_effQ (n - 2) ∣ j * (j - 1) * (j - 2) := by
  obtain ⟨_, hQ2_mul, hQ2_odd⟩ := c95_twelve_dvd_effQ_values h4n h3n (by omega)
  have hQ2_dvd_nm2 : c87_effQ (n - 2) ∣ n - 2 := ⟨2, by linarith⟩
  have hcop6 : Nat.Coprime (c87_effQ (n - 2)) 6 := by
    have hnot2 : ¬ 2 ∣ c87_effQ (n - 2) := by
      rw [Nat.odd_iff] at hQ2_odd; omega
    have hnot3 : ¬ 3 ∣ c87_effQ (n - 2) := by
      intro h3
      have h3nm2 : 3 ∣ n - 2 := dvd_trans h3 hQ2_dvd_nm2
      omega
    have hc2 : Nat.Coprime (c87_effQ (n - 2)) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    have hc3 : Nat.Coprime (c87_effQ (n - 2)) 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
    simpa only [show 2 * 3 = 6 by norm_num] using hc2.mul_right hc3
  have hQ2_dvd_nc3 : c87_effQ (n - 2) ∣ n.choose 3 := by
    have hdesc : n.descFactorial 3 = Nat.factorial 3 * n.choose 3 :=
      Nat.descFactorial_eq_factorial_mul_choose n 3
    have hdesc_eq : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
      ring
    have h6 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      rw [← hdesc_eq, hdesc, show Nat.factorial 3 = 6 by decide]
    have hd6 : c87_effQ (n - 2) ∣ 6 * n.choose 3 := by
      rw [h6]
      exact dvd_mul_of_dvd_right hQ2_dvd_nm2 _
    exact hcop6.dvd_of_dvd_mul_left hd6
  have hcop_ncj : Nat.Coprime (c87_effQ (n - 2)) (n.choose j) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpQ2 : p ∣ c87_effQ (n - 2) := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ n.choose j := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp3 : p ∣ n.choose 3 := dvd_trans hpQ2 hQ2_dvd_nc3
    have hp_ge3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpQ2
        rw [Nat.odd_iff] at hQ2_odd
        omega
      have := hp.two_le
      omega
    exact hno p hp hp_ge3 (Nat.dvd_gcd hp3 hpj)
  have hmul : n.choose j * j.choose 3 = n.choose 3 * (n - 3).choose (j - 3) :=
    Nat.choose_mul (by omega)
  have hd_prod : c87_effQ (n - 2) ∣ n.choose j * j.choose 3 := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hQ2_dvd_nc3 _
  have hd_j3 : c87_effQ (n - 2) ∣ j.choose 3 := hcop_ncj.dvd_of_dvd_mul_left hd_prod
  have hdesc_j : j.descFactorial 3 = Nat.factorial 3 * j.choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose j 3
  have hdesc_jeq : j.descFactorial 3 = j * (j - 1) * (j - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    ring
  rw [← hdesc_jeq, hdesc_j]
  exact dvd_mul_of_dvd_right hd_j3 _

private lemma c95_ABC_pos_and_quad_identity {n j x y z A B C : ℕ}
    (h4n : 4 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1 : n - 1 ∣ j * (j - 1))
    (hA : A * x ^ 2 * (n - 1) = j * (n - 2 + j))
    (hB : B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j))
    (hC : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j)) :
    let q := j * (j - 1) / (n - 1)
    2 ≤ q ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ C ∧
    B * y ^ 2 + 5 ≤ A * x ^ 2 ∧
    q * (C * z ^ 2) = 2 * (B * y ^ 2) * (B * y ^ 2 + 1) + q * (B * y ^ 2 + 1) ∧
    (A * x ^ 2) * (C * z ^ 2) + 1 =
      (A * x ^ 2) * (B * y ^ 2) + (B * y ^ 2) * (C * z ^ 2) +
      3 * (B * y ^ 2) ^ 2 + 2 * (n - 1) := by
  dsimp only
  set q := j * (j - 1) / (n - 1) with hq_def
  obtain ⟨h2q, hAX, hBY, _, _, _, hsum, _⟩ :=
    c93_ABC_linear_identities h4n hj hn hQ1 hA hB hC
  have hqmul : q * (n - 1) = j * (j - 1) := Nat.div_mul_cancel hQ1
  have hj0 : 0 < j := by clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul; omega
  have hj1 : 0 < j - 1 := by clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul; omega
  have hn2j : 0 < n - 2 + j := by clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul; omega
  have hn1j : 0 < n - 1 - j := by clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul; omega
  have h2n2j : 0 < 2 * n - 2 - j := by clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul; omega
  have hnj : 0 < n - j := by clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul; omega
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
    rw [hq0, zero_mul] at hqmul
    linarith [Nat.mul_pos hj0 hj1]
  have h2_le_q : 2 ≤ q := by
    obtain ⟨t, ht⟩ := h2q
    have ht' : q = 2 * t := by rw [hq_def]; exact ht
    clear h4n hQ1 hA hB hC hAX hBY hsum hq_def hqmul ht
    omega
  have hA_pos : 1 ≤ A := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul, zero_mul] at hA
    linarith [Nat.mul_pos hj0 hn2j]
  have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul, zero_mul] at hB
    linarith [Nat.mul_pos hj1 hn1j]
  have hC_pos : 1 ≤ C := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul, zero_mul] at hC
    linarith [Nat.mul_pos h2n2j hnj]
  have hBY_pos : 1 ≤ B * y ^ 2 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hB
    linarith [Nat.mul_pos hj1 hn1j]
  have hAX' : A * x ^ 2 = j + q := by rw [hq_def]; exact hAX
  have hBY' : B * y ^ 2 = j - 1 - q := by rw [hq_def]; exact hBY
  have hj_eq : j = B * y ^ 2 + q + 1 := by
    clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul hA_pos hB_pos hC_pos hAX'
    omega
  have hX_eq : A * x ^ 2 = B * y ^ 2 + 2 * q + 1 := by
    clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul hA_pos hB_pos hC_pos hBY'
    omega
  have hgap : B * y ^ 2 + 5 ≤ A * x ^ 2 := by
    clear h4n hQ1 hA hB hC h2q hAX hBY hsum hq_def hqmul hA_pos hB_pos hC_pos hAX' hBY'
    omega
  obtain ⟨hqZ, hXZ⟩ := c95_ABC_quad_identity_core hqmul hX_eq hj_eq hsum
  exact ⟨h2_le_q, hA_pos, hB_pos, hC_pos, hgap, hqZ, hXZ⟩

private lemma c95_ninety_six_dvd_strict_three_buckets {n j : ℕ}
    (h32 : 32 ∣ n) (h3n : 3 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ x y z A B C,
      5 ≤ x ∧ 5 ≤ y ∧ 5 ≤ z ∧ Odd x ∧ Odd y ∧ Odd z ∧
      2 * x * y * z = n - 2 ∧
      x ∣ j ∧ y ∣ j - 1 ∧ z ∣ j - 2 ∧
      A * x ^ 2 * (n - 1) = j * (n - 2 + j) ∧
      B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j) ∧
      C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j) ∧
      (A * x ^ 2) * (C * z ^ 2) + 1 =
        (A * x ^ 2) * (B * y ^ 2) + (B * y ^ 2) * (C * z ^ 2) +
        3 * (B * y ^ 2) ^ 2 + 2 * (n - 1) := by
  have h4n : 4 ∣ n := dvd_trans (by norm_num : 4 ∣ 32) h32
  obtain ⟨hQ1_eq, hQ2_mul, hQ2_odd⟩ := c95_twelve_dvd_effQ_values h4n h3n (by omega)
  have hQ1 : n - 1 ∣ j * (j - 1) := by
    have := c92_i3_Q1_dvd_j_mul_pred hj hn hno
    rwa [hQ1_eq] at this
  have hQ2_triple := c95_twelve_dvd_Q2_dvd_j_triple h4n h3n hj hn hno
  have hQ2_pos : 0 < c87_effQ (n - 2) := by omega
  obtain ⟨x, y, z, hxyz, hxj, hyj, hzj⟩ := c95_dvd_mul_three_split hQ2_pos hQ2_triple
  have h2xyz : 2 * x * y * z = n - 2 := by
    calc 2 * x * y * z = 2 * (x * y * z) := by ring
      _ = 2 * c87_effQ (n - 2) := by rw [hxyz]
      _ = n - 2 := hQ2_mul
  have hodd_xyz : Odd (x * y * z) := by rwa [hxyz]
  have hx_odd : Odd x := (Nat.odd_mul.mp (Nat.odd_mul.mp hodd_xyz).1).1
  have hy_odd : Odd y := (Nat.odd_mul.mp (Nat.odd_mul.mp hodd_xyz).1).2
  have hz_odd : Odd z := (Nat.odd_mul.mp hodd_xyz).2
  obtain ⟨hno_xy, hno_yz, hno_xz⟩ := c95_twelve_dvd_two_bucket_elim h4n h3n hj hn hno
  have hx_ne1 : x ≠ 1 := by
    intro hx1; apply hno_yz
    rw [← hxyz, hx1, one_mul]
    exact mul_dvd_mul hyj hzj
  have hy_ne1 : y ≠ 1 := by
    intro hy1; apply hno_xz
    rw [← hxyz, hy1, mul_one]
    exact mul_dvd_mul hxj hzj
  have hz_ne1 : z ≠ 1 := by
    intro hz1; apply hno_xy
    rw [← hxyz, hz1, mul_one]
    exact mul_dvd_mul hxj hyj
  have hxn : x ∣ n - 2 := ⟨2 * y * z, by rw [← h2xyz]; ring⟩
  have hyn : y ∣ n - 2 := ⟨2 * x * z, by rw [← h2xyz]; ring⟩
  have hzn : z ∣ n - 2 := ⟨2 * x * y, by rw [← h2xyz]; ring⟩
  have h5_of : ∀ d, Odd d → d ≠ 1 → d ∣ n - 2 → 5 ≤ d := by
    intro d hd_odd hd1 hdn
    have hd_not3 : ¬ 3 ∣ d := by
      intro h3d
      have : 3 ∣ n - 2 := dvd_trans h3d hdn
      omega
    rw [Nat.odd_iff] at hd_odd
    omega
  have hx5 : 5 ≤ x := h5_of x hx_odd hx_ne1 hxn
  have hy5 : 5 ≤ y := h5_of y hy_odd hy_ne1 hyn
  have hz5 : 5 ≤ z := h5_of z hz_odd hz_ne1 hzn
  have hcop_nm2 : Nat.Coprime (n - 2) (n - 1) := by
    have hsucc : n - 1 = (n - 2) + 1 := by omega
    rw [hsucc]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hx2 := c92_three_dvd_bucket_x_dvd (by omega) (by omega) hxn hxj (Nat.Coprime.coprime_dvd_left hxn hcop_nm2) hQ1
  have hy2 := c92_three_dvd_bucket_y_dvd (by omega) (by omega) hyn hyj (Nat.Coprime.coprime_dvd_left hyn hcop_nm2) hQ1
  have hz2 := c92_three_dvd_bucket_z_dvd (by omega) hn hzn hzj (Nat.Coprime.coprime_dvd_left hzn hcop_nm2) hQ1
  obtain ⟨A, hA'⟩ := hx2
  obtain ⟨B, hB'⟩ := hy2
  obtain ⟨C, hC'⟩ := hz2
  have hA : A * x ^ 2 * (n - 1) = j * (n - 2 + j) := by rw [hA']; ring
  have hB : B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j) := by rw [hB']; ring
  have hC : C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j) := by rw [hC']; ring
  obtain ⟨_, _, _, _, _, _, hquad⟩ := c95_ABC_pos_and_quad_identity h4n hj hn hQ1 hA hB hC
  exact ⟨x, y, z, A, B, C, hx5, hy5, hz5, hx_odd, hy_odd, hz_odd, h2xyz, hxj, hyj, hzj, hA, hB, hC, hquad⟩

private lemma c96_Q1_dvd_k_mul_effT_sub_k {n j T Q0 Q1 k : ℕ}
    (hTQ : T * Q0 = n) (hj : j = k * Q0) (hk1 : 1 ≤ k) (hkT : k < T)
    (hQ0 : 1 ≤ Q0) (hQ1n : Q1 ∣ n - 1) (hQ1j : Q1 ∣ j * (j - 1)) :
    Q1 ∣ k * (T - k) := by
  have hQ0n : Q0 ∣ n := ⟨T, by linarith⟩
  have h1n : 1 ≤ n := by nlinarith
  have hcop : Nat.Coprime Q1 Q0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Q1.gcd Q0 ∣ n - 1 := dvd_trans (Nat.gcd_dvd_left Q1 Q0) hQ1n
    have h2 : Q1.gcd Q0 ∣ n := dvd_trans (Nat.gcd_dvd_right Q1 Q0) hQ0n
    have h3 : Q1.gcd Q0 ∣ n - (n - 1) := Nat.dvd_sub h2 h1
    have h4 : n - (n - 1) = 1 := by omega
    rw [h4] at h3
    exact Nat.dvd_one.mp h3
  have hQ1kj : Q1 ∣ k * (k * Q0 - 1) := by
    have hre : j * (j - 1) = Q0 * (k * (k * Q0 - 1)) := by
      rw [hj]; ring
    rw [hre] at hQ1j
    exact hcop.dvd_of_dvd_mul_left hQ1j
  have hkj1 : 1 ≤ k * Q0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hid : k * (T - k) + T * (k * (k * Q0 - 1)) = k ^ 2 * (n - 1) := by
    set d := T - k
    set u := k * Q0 - 1
    have hT : T = d + k := by omega
    have hu : k * Q0 = u + 1 := by omega
    have hmul : k * (n - 1) + k = (d * u + d + k * u) + k := by
      have hn : (n - 1) + 1 = n := by omega
      calc k * (n - 1) + k = k * ((n - 1) + 1) := by ring
        _ = k * (T * Q0) := by rw [hn, hTQ]
        _ = T * (k * Q0) := by ring
        _ = (d + k) * (u + 1) := by rw [hT, hu]
        _ = (d * u + d + k * u) + k := by ring
    have hcancel : k * (n - 1) = d * u + d + k * u := Nat.add_right_cancel hmul
    calc k * d + T * (k * u)
        = k * d + (d + k) * (k * u) := by rw [hT]
      _ = k * (d * u + d + k * u) := by ring
      _ = k * (k * (n - 1)) := by rw [← hcancel]
      _ = k ^ 2 * (n - 1) := by ring
  have hdvd_rhs : Q1 ∣ k ^ 2 * (n - 1) := dvd_mul_of_dvd_right hQ1n (k ^ 2)
  have hdvd_t2 : Q1 ∣ T * (k * (k * Q0 - 1)) := dvd_mul_of_dvd_right hQ1kj T
  rw [← hid] at hdvd_rhs
  exact (Nat.dvd_add_left hdvd_t2).mp hdvd_rhs

private lemma c96_six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.factorial] at h
  linarith

private lemma c96_prime_dvd_choose_three_of_ge5_dvd_pred {n p : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd : p ∣ n - 1) :
    3 ≤ p ∧ p ∣ n.choose 3 := by
  refine ⟨by omega, ?_⟩
  have h6 : p ∣ 6 * n.choose 3 := by
    rw [c96_six_mul_choose_three]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd n) (n - 2)
  have hcop : Nat.Coprime p 6 := hp.coprime_iff_not_dvd.mpr fun h => by
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) h
    have hcases : p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl
    · exact absurd h (by decide)
    · exact absurd hp (by decide)
  exact hcop.dvd_of_dvd_mul_left h6

private lemma c96_three_dvd_choose_three_of_nine_dvd_pred {n : ℕ} (hd : 9 ∣ n - 1) :
    3 ∣ n.choose 3 := by
  obtain ⟨t, ht⟩ := hd
  have h2 : 3 ∣ 2 * n.choose 3 := by
    refine ⟨n * t * (n - 2), ?_⟩
    have h6 := c96_six_mul_choose_three n
    rw [ht] at h6
    have hring : n * (9 * t) * (n - 2) = 3 * (3 * (n * t * (n - 2))) := by ring
    linarith
  exact (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left h2

private lemma c96_i3_cross_dvd_of_hno {n j T Q0 Q1 : ℕ}
    (hTQ : T * Q0 = n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ0_ge5 : ∀ p, Nat.Prime p → p ∣ Q0 → 5 ≤ p)
    (hQ1n : Q1 ∣ n - 1)
    (hQ1_p : ∀ p, Nat.Prime p → p ∣ Q1 → 3 ≤ p ∧ p ∣ n.choose 3)
    (hno : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ k, 1 ≤ k ∧ 2 * k < T ∧ Q1 ∣ k * (T - k) := by
  have hQ0_pos : 1 ≤ Q0 := by
    by_contra h0
    have : Q0 = 0 := by omega
    rw [this, mul_zero] at hTQ; omega
  have hcop0 : Nat.Coprime Q0 (n.choose j) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpQ0 : p ∣ Q0 := dvd_trans hpd (Nat.gcd_dvd_left Q0 (n.choose j))
    have hpnj : p ∣ n.choose j := dvd_trans hpd (Nat.gcd_dvd_right Q0 (n.choose j))
    have hp5 : 5 ≤ p := hQ0_ge5 p hp hpQ0
    have hpn : p ∣ n := dvd_trans hpQ0 ⟨T, by linarith⟩
    have hp6c3 : p ∣ 6 * n.choose 3 := by
      rw [c96_six_mul_choose_three]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpn (n - 1)) (n - 2)
    have hcop6 : Nat.Coprime p 6 := hp.coprime_iff_not_dvd.mpr fun h => by
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) h
      have h6 : p = 5 ∨ p = 6 := by omega
      rcases h6 with rfl | rfl
      · exact absurd h (by decide)
      · exact absurd hp (by decide)
    exact hno p hp (by omega) (Nat.dvd_gcd (hcop6.dvd_of_dvd_mul_left hp6c3) hpnj)
  have hmul1 : n.choose j * j = n * (n - 1).choose (j - 1) := by
    have h := Nat.choose_mul (n := n) (k := j) (s := 1) (by omega)
    simp only [Nat.choose_one_right] at h; exact h
  have hQ0j : Q0 ∣ j := hcop0.dvd_of_dvd_mul_left (by
    rw [hmul1]; exact dvd_mul_of_dvd_left ⟨T, by linarith⟩ _)
  obtain ⟨k, hk_eq⟩ := hQ0j
  have hj_eq : j = k * Q0 := by linarith
  have hcop1 : Nat.Coprime Q1 (n.choose j) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨hp3, hpc3⟩ := hQ1_p p hp (dvd_trans hpd (Nat.gcd_dvd_left Q1 (n.choose j)))
    exact hno p hp hp3 (Nat.dvd_gcd hpc3 (dvd_trans hpd (Nat.gcd_dvd_right Q1 (n.choose j))))
  have hmul2 : n.choose j * (j * (j - 1)) = n * (n - 1) * (n - 2).choose (j - 2) := by
    have h := Nat.choose_mul (n := n) (k := j) (s := 2) (by omega)
    have hj2 : 2 * j.choose 2 = j * (j - 1) := by
      have hd := Nat.descFactorial_eq_factorial_mul_choose j 2
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.factorial] at hd
      linarith
    have hn2 : 2 * n.choose 2 = n * (n - 1) := by
      have hd := Nat.descFactorial_eq_factorial_mul_choose n 2
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.factorial] at hd
      linarith
    calc n.choose j * (j * (j - 1))
        = 2 * (n.choose j * j.choose 2) := by rw [← hj2]; ring
      _ = 2 * (n.choose 2 * (n - 2).choose (j - 2)) := by rw [h]
      _ = (2 * n.choose 2) * (n - 2).choose (j - 2) := by ring
      _ = n * (n - 1) * (n - 2).choose (j - 2) := by rw [hn2]
  have hQ1j : Q1 ∣ j * (j - 1) := hcop1.dvd_of_dvd_mul_left (by
    rw [hmul2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ1n n) _)
  have hk1 : 1 ≤ k := by nlinarith
  have h2kT : 2 * k < T := by nlinarith
  exact ⟨k, hk1, h2kT, c96_Q1_dvd_k_mul_effT_sub_k hTQ hj_eq hk1 (by omega) hQ0_pos hQ1n hQ1j⟩

private lemma c96_i3_prime_m_elim {j T m Q1 : ℕ}
    (hj : 3 < j) (hn : 2 * j + 2 ≤ T * m) (hm : Nat.Prime m) (hm5 : 5 ≤ m)
    (hQ1n : Q1 ∣ T * m - 1)
    (hQ1p : ∀ p, Nat.Prime p → p ∣ Q1 → 3 ≤ p ∧ p ∣ (T * m).choose 3)
    (hkill : ∀ k, 1 ≤ k → 2 * k < T → ¬ Q1 ∣ k * (T - k)) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ ((T * m).choose 3).gcd ((T * m).choose j) := by
  by_contra hno
  have hno' : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ ((T * m).choose 3).gcd ((T * m).choose j) :=
    fun p hp hp3 hd => hno ⟨p, hp, hp3, hd⟩
  have hQ0_ge5 : ∀ p, Nat.Prime p → p ∣ m → 5 ≤ p := fun p hp hpd => by
    rw [(Nat.prime_dvd_prime_iff_eq hp hm).mp hpd]; exact hm5
  obtain ⟨k, hk1, hk2, hdvd⟩ :=
    c96_i3_cross_dvd_of_hno rfl hj hn hQ0_ge5 hQ1n hQ1p hno'
  exact hkill k hk1 hk2 hdvd

private lemma c96_i3_prime_m_prime_Q1_elim {j T m Q1 : ℕ}
    (hj : 3 < j) (hn : 2 * j + 2 ≤ T * m)
    (hm : Nat.Prime m) (hm5 : 5 ≤ m)
    (hQ1 : Nat.Prime Q1) (hQ1T : T ≤ Q1) (hQ15 : 5 ≤ Q1) (hQ1n : Q1 ∣ T * m - 1) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ ((T * m).choose 3).gcd ((T * m).choose j) := by
  refine c96_i3_prime_m_elim hj hn hm hm5 hQ1n ?_ ?_
  · intro p hp hpd
    rw [(Nat.prime_dvd_prime_iff_eq hp hQ1).mp hpd]
    exact c96_prime_dvd_choose_three_of_ge5_dvd_pred hQ1 hQ15 hQ1n
  · intro k hk1 hk2 hdvd
    rcases hQ1.dvd_mul.mp hdvd with h1 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

private lemma c96_erdos699_i3_v2_eq_5_not_three_dvd {n j : ℕ}
    (h32 : 32 ∣ n) (h64 : ¬ 64 ∣ n) (h3 : ¬ 3 ∣ n)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  obtain ⟨m, rfl⟩ := h32
  have hm2 : ¬ 2 ∣ m := fun ⟨t, ht⟩ => h64 ⟨t, by linarith⟩
  have hm3 : ¬ 3 ∣ m := fun ⟨t, ht⟩ => h3 ⟨32 * t, by linarith⟩
  have hm_ne : m ≠ 0 := by omega
  have heffT : c87_effT (32 * m) = 32 := by
    have hfac : (32 * m).factorization 2 = 5 := by
      have h32p : (32 : ℕ) = 2 ^ 5 := by norm_num
      rw [Nat.factorization_mul (by norm_num) hm_ne, Finsupp.add_apply, h32p,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hm2]
    rcases c87_effT_cases (32 * m) with h | h
    · rw [h, hfac]; norm_num
    · exfalso
      have hd3 : 3 ∣ c87_effT (32 * m) := by rw [h]; exact dvd_mul_right 3 _
      exact h3 (dvd_trans hd3 (c87_effT_dvd (32 * m)))
  by_cases hm25 : 25 ≤ m
  · exact c90_erdos699_i3_of_bound_effT hj hn (by rw [heffT]; omega)
  · have hcases : m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19 ∨ m = 23 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c92_erdos699_i3_n32 hj hn
    · exact c96_i3_prime_m_prime_Q1_elim hj hn (by norm_num) (by omega)
        (by norm_num) (by omega) (by omega) (show 53 ∣ 32 * 5 - 1 by norm_num)
    · exact c96_i3_prime_m_prime_Q1_elim hj hn (by norm_num) (by omega)
        (by norm_num) (by omega) (by omega) (show 223 ∣ 32 * 7 - 1 by norm_num)
    · refine c96_i3_prime_m_elim hj hn (by norm_num) (by omega)
        (show 351 ∣ 32 * 11 - 1 by norm_num) ?_ ?_
      · intro p hp hpd
        have hmul : p ∣ 3 ^ 3 * 13 := hpd
        rcases hp.dvd_mul.mp hmul with h1 | h2
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h1)]
          exact ⟨by omega, c96_three_dvd_choose_three_of_nine_dvd_pred (by norm_num)⟩
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2]
          exact c96_prime_dvd_choose_three_of_ge5_dvd_pred (by norm_num) (by omega) (by norm_num)
      · intro k hk1 hk2 hdvd
        have hpos : 0 < k * (32 - k) := Nat.mul_pos (by omega) (by omega)
        have hle := Nat.le_of_dvd hpos hdvd
        have hsq : 4 * (k * (32 - k)) ≤ 32 ^ 2 := by
          have h4 := c95_four_mul_le_add_sq k (32 - k)
          have hsum : k + (32 - k) = 32 := by omega
          rw [hsum] at h4; linarith
        omega
    · exact c96_i3_prime_m_prime_Q1_elim hj hn (by norm_num) (by omega)
        (by norm_num) (by omega) (by omega) (show 83 ∣ 32 * 13 - 1 by norm_num)
    · exact c96_i3_prime_m_prime_Q1_elim hj hn (by norm_num) (by omega)
        (by norm_num) (by omega) (by omega) (show 181 ∣ 32 * 17 - 1 by norm_num)
    · exact c96_i3_prime_m_prime_Q1_elim hj hn (by norm_num) (by omega)
        (by norm_num) (by omega) (by omega) (show 607 ∣ 32 * 19 - 1 by norm_num)
    · refine c96_i3_prime_m_elim hj hn (by norm_num) (by omega)
        (show 49 ∣ 32 * 23 - 1 by norm_num) ?_ ?_
      · intro p hp hpd
        have h7 : p ∣ 7 ^ 2 := hpd
        rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h7)]
        exact c96_prime_dvd_choose_three_of_ge5_dvd_pred (by norm_num) (by omega) (by norm_num)
      · intro k hk1 hk2 hdvd
        have hp7 : Nat.Prime 7 := by norm_num
        by_cases h7k : 7 ∣ k
        · have h7sub : ¬ 7 ∣ 32 - k := by omega
          have hcop : Nat.Coprime 49 (32 - k) :=
            (hp7.coprime_iff_not_dvd.mpr h7sub).pow_left 2
          have h49k : 49 ∣ k := hcop.dvd_of_dvd_mul_right hdvd
          exact absurd (Nat.le_of_dvd (by omega) h49k) (by omega)
        · have hcop : Nat.Coprime 49 k :=
            (hp7.coprime_iff_not_dvd.mpr h7k).pow_left 2
          have h49s : 49 ∣ 32 - k := hcop.dvd_of_dvd_mul_left hdvd
          exact absurd (Nat.le_of_dvd (by omega) h49s) (by omega)

private lemma c96_erdos699_i3_n64 {j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ 64) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ ((64 : ℕ).choose 3).gcd ((64 : ℕ).choose j) := by
  by_contra hno
  have hc3 : (64 : ℕ).choose 3 = 41664 := by
    have h := c96_six_mul_choose_three 64; omega
  have h31 : ¬ 31 ∣ (64 : ℕ).choose j := fun hd =>
    hno ⟨31, by norm_num, by omega, Nat.dvd_gcd (by rw [hc3]; norm_num) hd⟩
  have h7 : ¬ 7 ∣ (64 : ℕ).choose j := fun hd =>
    hno ⟨7, by norm_num, by omega, Nat.dvd_gcd (by rw [hc3]; norm_num) hd⟩
  have hm31 : j % 31 ^ 1 ≤ 64 % 31 ^ 1 := c88_kummer_mod_pow_le (by norm_num) h31 1
  have hm7 : j % 7 ^ 1 ≤ 64 % 7 ^ 1 := c88_kummer_mod_pow_le (by norm_num) h7 1
  simp only [pow_one] at hm31 hm7
  have hj31 : j = 31 := by omega
  subst hj31
  omega

private lemma c97_effQ_prime_ge5 {n p : ℕ} (hn : n ≠ 0) (h3 : ¬ 3 ∣ n)
    (hp : Nat.Prime p) (hpQ : p ∣ c87_effQ n) : 5 ≤ p := by
  have hpn : p ∣ n := dvd_trans hpQ ⟨c87_effT n, by rw [mul_comm]; exact (c87_effT_mul_effQ n).symm⟩
  have hp2 : p ≠ 2 := by intro h; subst h; exact c87_effQ_odd n hn hpQ
  have hp3 : p ≠ 3 := by intro h; subst h; exact h3 hpn
  have hp4 : p ≠ 4 := by intro h; subst h; exact absurd hp (by decide)
  have := hp.two_le
  omega

private lemma c97_i3_not_three_dvd_effT_sq_bound {n j : ℕ}
    (h2 : 2 ∣ n) (h3 : ¬ 3 ∣ n) (h39 : ¬ 3 ∣ n - 1 ∨ 9 ∣ n - 1)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) (hbound : c87_effT n ^ 2 ≤ 4 * (n - 1)) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hQ0_ge5 : ∀ p, Nat.Prime p → p ∣ c87_effQ n → 5 ≤ p :=
    fun p hp hpQ => c97_effQ_prime_ge5 (by omega) h3 hp hpQ
  have hQ1_p : ∀ p, Nat.Prime p → p ∣ n - 1 → 3 ≤ p ∧ p ∣ n.choose 3 := by
    intro p hp hpn1
    have hp2 : p ≠ 2 := by
      intro h; subst h; obtain ⟨m, hm⟩ := h2; obtain ⟨r, hr⟩ := hpn1; omega
    by_cases hp3 : p = 3
    · subst hp3
      refine ⟨le_rfl, ?_⟩
      rcases h39 with hnot3 | h9
      · exact absurd hpn1 hnot3
      · exact c96_three_dvd_choose_three_of_nine_dvd_pred h9
    · have hp4 : p ≠ 4 := by intro h; subst h; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      exact c96_prime_dvd_choose_three_of_ge5_dvd_pred hp hp5 hpn1
  obtain ⟨k, hk1, hkT, hdvd⟩ :=
    c96_i3_cross_dvd_of_hno (c87_effT_mul_effQ n) hj hn hQ0_ge5 dvd_rfl hQ1_p hno
  have hle : n - 1 ≤ k * (c87_effT n - k) :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
  have hT : c87_effT n = 2 * k + (c87_effT n - 2 * k) := by omega
  have hTk : c87_effT n - k = k + (c87_effT n - 2 * k) := by omega
  have hd : 1 ≤ c87_effT n - 2 * k := by omega
  have hsq : 1 ≤ (c87_effT n - 2 * k) ^ 2 := by nlinarith
  have hid : 4 * (k * (c87_effT n - k)) + (c87_effT n - 2 * k) ^ 2 = c87_effT n ^ 2 := by
    rw [hTk]; conv_rhs => rw [hT]
    ring
  omega

private lemma c97_i3_not_three_dvd_prime_ge_effT_elim {n j p : ℕ}
    (h3 : ¬ 3 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hTp : c87_effT n ≤ p) (hpn : p ∣ n - 1) :
    ∃ q, Nat.Prime q ∧ 3 ≤ q ∧ q ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hQ0_ge5 : ∀ q, Nat.Prime q → q ∣ c87_effQ n → 5 ≤ q :=
    fun q hq hqQ => c97_effQ_prime_ge5 (by omega) h3 hq hqQ
  have hQ1_p : ∀ q, Nat.Prime q → q ∣ p → 3 ≤ q ∧ q ∣ n.choose 3 := by
    intro q hq hqp
    rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl
    · exact absurd hq (by decide)
    · exact c96_prime_dvd_choose_three_of_ge5_dvd_pred hp hp5 hpn
  obtain ⟨k, hk1, hkT, hdvd⟩ :=
    c96_i3_cross_dvd_of_hno (c87_effT_mul_effQ n) hj hn hQ0_ge5 hpn hQ1_p hno
  rcases hp.dvd_mul.mp hdvd with hpk | hpTk
  · have := Nat.le_of_dvd (by omega) hpk; omega
  · have := Nat.le_of_dvd (by omega) hpTk; omega

private lemma c97_effT_eq_64 {n : ℕ} (h64 : 64 ∣ n) (h128 : ¬ 128 ∣ n) (h3 : ¬ 3 ∣ n) :
    c87_effT n = 64 := by
  have hn0 : n ≠ 0 := by intro h; subst h; exact h128 (dvd_zero 128)
  have hfac : n.factorization 2 = 6 := by
    have hge : 6 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp h64
    have hlt : ¬ 7 ≤ n.factorization 2 := fun hle =>
      h128 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mpr hle)
    omega
  rcases c87_effT_cases n with h1 | h2
  · rw [h1, hfac]; rfl
  · exact absurd (dvd_trans ⟨2 ^ n.factorization 2, h2⟩ (c87_effT_dvd n)) h3

private lemma c97_i3_not_three_dvd_Q1_no_k_elim {n j Q1 : ℕ}
    (h3 : ¬ 3 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hQ1n : Q1 ∣ n - 1) (h2Q : ¬ 2 ∣ Q1) (h3Q : ¬ 3 ∣ Q1)
    (hnok : ∀ k, 1 ≤ k → 2 * k < c87_effT n → ¬ Q1 ∣ k * (c87_effT n - k)) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hQ0_ge5 : ∀ p, Nat.Prime p → p ∣ c87_effQ n → 5 ≤ p :=
    fun p hp hpQ => c97_effQ_prime_ge5 (by omega) h3 hp hpQ
  have hQ1_p : ∀ p, Nat.Prime p → p ∣ Q1 → 3 ≤ p ∧ p ∣ n.choose 3 := by
    intro p hp hpQ
    have hp2 : p ≠ 2 := by intro h; subst h; exact h2Q hpQ
    have hp3 : p ≠ 3 := by intro h; subst h; exact h3Q hpQ
    have hp4 : p ≠ 4 := by intro h; subst h; exact absurd hp (by decide)
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    exact c96_prime_dvd_choose_three_of_ge5_dvd_pred hp hp5 (dvd_trans hpQ hQ1n)
  obtain ⟨k, hk1, hkT, hdvd⟩ :=
    c96_i3_cross_dvd_of_hno (c87_effT_mul_effQ n) hj hn hQ0_ge5 hQ1n hQ1_p hno
  exact hnok k hk1 hkT hdvd

private lemma c97_v6_small_Q1_no_k (Q1 : ℕ) (hQ : Q1 = 319 ∨ Q1 = 703 ∨ Q1 = 533) :
    ∀ k, 1 ≤ k → 2 * k < 64 → ¬ Q1 ∣ k * (64 - k) := by
  have hchk : ∀ Q ∈ ([319, 703, 533] : List ℕ), ∀ k : Fin 32,
      1 ≤ k.1 → ¬ Q ∣ k.1 * (64 - k.1) := by decide
  intro k hk1 hk2
  have hmem : Q1 ∈ ([319, 703, 533] : List ℕ) := by
    rcases hQ with rfl | rfl | rfl <;> simp only [List.mem_cons, true_or, or_true]
  exact hchk Q1 hmem ⟨k, by omega⟩ hk1

private lemma c97_erdos699_i3_v2_eq_6_not_three_dvd {n j : ℕ}
    (h64 : 64 ∣ n) (h128 : ¬ 128 ∣ n) (h3 : ¬ 3 ∣ n)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  have hT : c87_effT n = 64 := c97_effT_eq_64 h64 h128 h3
  by_cases hbd : 3 * (c87_effT n) ^ 2 < 4 * (n - 1)
  · exact c90_erdos699_i3_of_bound_effT hj hn hbd
  obtain ⟨m, rfl⟩ := h64
  have hm_odd : ¬ 2 ∣ m := by intro ⟨r, hr⟩; exact h128 ⟨r, by omega⟩
  have hm_n3 : ¬ 3 ∣ m := by intro ⟨r, hr⟩; exact h3 ⟨64 * r, by omega⟩
  have hm_le : m ≤ 47 := by rw [hT] at hbd; omega
  by_cases h1 : m = 1
  · subst h1; exact c96_erdos699_i3_n64 hj hn
  by_cases hsq : 17 ≤ m ∧ (¬ 3 ∣ 64 * m - 1 ∨ 9 ∣ 64 * m - 1)
  · exact c97_i3_not_three_dvd_effT_sq_bound ⟨32 * m, by omega⟩ h3 hsq.2 hj hn (by rw [hT]; omega)
  have hcases : m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 25 ∨ m = 31 ∨ m = 43 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c97_i3_not_three_dvd_Q1_no_k_elim (Q1 := 319) h3 hj hn dvd_rfl (by decide) (by decide)
      (by rw [hT]; exact c97_v6_small_Q1_no_k 319 (Or.inl rfl))
  · exact c97_i3_not_three_dvd_prime_ge_effT_elim (p := 149) h3 hj hn (by norm_num) (by omega)
      (by rw [hT]; omega) (by norm_num)
  · exact c97_i3_not_three_dvd_Q1_no_k_elim (Q1 := 703) h3 hj hn dvd_rfl (by decide) (by decide)
      (by rw [hT]; exact c97_v6_small_Q1_no_k 703 (Or.inr (Or.inl rfl)))
  · exact c97_i3_not_three_dvd_prime_ge_effT_elim (p := 277) h3 hj hn (by norm_num) (by omega)
      (by rw [hT]; omega) (by norm_num)
  · exact c97_i3_not_three_dvd_Q1_no_k_elim (Q1 := 533) h3 hj hn ⟨3, by norm_num⟩ (by decide)
      (by decide) (by rw [hT]; exact c97_v6_small_Q1_no_k 533 (Or.inr (Or.inr rfl)))
  · exact c97_i3_not_three_dvd_prime_ge_effT_elim (p := 661) h3 hj hn (by norm_num) (by omega)
      (by rw [hT]; omega) (by norm_num)
  · exact c97_i3_not_three_dvd_prime_ge_effT_elim (p := 131) h3 hj hn (by norm_num) (by omega)
      (by rw [hT]; omega) (by norm_num)

-- Public theorem wrappers under namespace Erdos699

theorem erdos699_i_le_two (n i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hij : i < j) (hjn : j < n) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c59_erdos699_i_le_2 n i j hi1 hi2 hij hjn

theorem erdos699_j_sq_lt_n (n i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hsq : j ^ 2 < n) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c30_erdos699_large_n n i j hi hij hjn hsq

theorem erdos699_boundary_complete (n i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c64b_erdos699_boundary_complete n i j hi hij hn_lo hn_hi

theorem erdos699_j_le_two_i (n i j : ℕ)
    (h61 : 2 ^ 61 ≤ i) (hij : i < j) (hj2 : j ≤ 2 * i) (hjn : j ≤ n / 2) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c34_erdos699_lt_two_mul n i j h61 hij hj2 hjn

theorem erdos699_near_central_explicit (n i j : ℕ)
    (hi : 24 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hbd : (n - 2 * j + i) ^ 36 < n - i + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c84_erdos699_near_central_explicit n i j hi hij hn hbd

theorem erdos699_farey_explicit (n i j m k : ℕ)
    (hi : 24 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hk : 2 ≤ k) (hmk : m < k) (hcop : Nat.Coprime m k)
    (hbd : (((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)).natAbs + k * i) ^ (18 * (k + 1)) < n - i + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c84_erdos699_farey_explicit n i j m k hi hij hn hk hmk hcop hbd

theorem erdos699_of_j_pow_half_log_le (n i j : ℕ) (hi : 256 ≤ i) (hij : i < j)
    (hjn : j < n) (hbd : j ^ (Nat.log 2 i / 2) ≤ n ^ (Nat.log 2 i / 2 - 3)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c86_erdos699_of_j_pow_half_log_le n i j hi hij hjn hbd

theorem erdos699_of_j_pow_le_n_pow_pred (n i j b : ℕ) (hb : 2 ≤ b)
    (hi : 2 ^ (6 * b) ≤ i) (hij : i < j) (hjn : j < n) (hbd : j ^ b ≤ n ^ (b - 1)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c86_erdos699_of_j_pow_le_n_pow_pred n i j b hb hi hij hjn hbd

theorem erdos699_real_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ I0 : ℕ, ∀ n i j : ℕ, I0 ≤ i → i < j → j < n → (j : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) :=
  c86_erdos699_real_subpower_unconditional ε hε

theorem erdos699_linear_ratio_large_n (c : ℕ) (hc : 1 ≤ c) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → 1 ≤ i → i < j → 2 * j ≤ n → n ≤ c * i →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) :=
  c84_erdos699_interior_large_i c hc

theorem erdos699_polylog_of_psi_err (B : ℕ) (C : ℝ)
    (hpsi : ∀ᶠ m : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        C * (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 2)) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → i < j → 2 * j ≤ n →
      (n : ℝ) / (Real.log (n : ℝ)) ^ B ≤ (i : ℝ) →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) :=
  c86_erdos699_polylog_of_const_psi_err B C hpsi

theorem erdos699_i3_not_dvd_32 {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (h32 : ¬ 32 ∣ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) :=
  c89_erdos699_i3_not_dvd_32 (n := n) (j := j) hj hn h32

theorem erdos699_i3_v2_eq_5_not_three_dvd {n j : ℕ}
    (h32 : 32 ∣ n) (h64 : ¬ 64 ∣ n) (h3 : ¬ 3 ∣ n)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) :=
  c96_erdos699_i3_v2_eq_5_not_three_dvd (n := n) (j := j) h32 h64 h3 hj hn

theorem erdos699_i3_v2_eq_6_not_three_dvd {n j : ℕ}
    (h64 : 64 ∣ n) (h128 : ¬ 128 ∣ n) (h3 : ¬ 3 ∣ n)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) :=
  c97_erdos699_i3_v2_eq_6_not_three_dvd (n := n) (j := j) h64 h128 h3 hj hn

theorem erdos699_i3_ninety_six_dvd_strict_three_buckets {n j : ℕ}
    (h32 : 32 ∣ n) (h3n : 3 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ x y z A B C,
      5 ≤ x ∧ 5 ≤ y ∧ 5 ≤ z ∧ Odd x ∧ Odd y ∧ Odd z ∧
      2 * x * y * z = n - 2 ∧
      x ∣ j ∧ y ∣ j - 1 ∧ z ∣ j - 2 ∧
      A * x ^ 2 * (n - 1) = j * (n - 2 + j) ∧
      B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j) ∧
      C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j) ∧
      (A * x ^ 2) * (C * z ^ 2) + 1 =
        (A * x ^ 2) * (B * y ^ 2) + (B * y ^ 2) * (C * z ^ 2) +
        3 * (B * y ^ 2) ^ 2 + 2 * (n - 1) :=
  c95_ninety_six_dvd_strict_three_buckets (n := n) (j := j) h32 h3n hj hn hno

end Erdos699
