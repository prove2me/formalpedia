-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T14:51:06.711722+00:00
-- url     : https://prove2.me/submissions/fb4366a1-dc46-4de6-a65f-c01590eeddaf

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Theorems.hex_e9.hex_23.Thm_SampQueryLB_WarmSLC_proposition_4_2
import Theorems.hex_4c.hex_7b.Thm_ConvexOptimization_prekopa_leindler

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Prop42.Grad
  P2M.SampQueryLB.Warm.Convex
  P2M.SampQueryLB.Warm.Slab
  P2M.SampQueryLB.Warm.PL
  P2M.SampQueryLB.Prop42.Minimizer
  P2M.SampQueryLB.Warm.Init
  P2M.SampQueryLB.Tensor.Telescope
  P2M.SampQueryLB.Tensor.Slots
  P2M.SampQueryLB.Tensor.Levels
  P2M.SampQueryLB.Tensor.Cutoff
  P2M.SampQueryLB.Tensor.Feat
  P2M.SampQueryLB.Family.Smooth
  P2M.SampQueryLB.Params
  P2M.SampQueryLB.Beta
  P2M.SampQueryLB.Gate.Cuts
  P2M.SampQueryLB.Degs
  P2M.SampQueryLB.Gate.Smooth
  P2M.SampQueryLB.Gate.Prefix
  P2M.SampQueryLB.Warm.Even
  P2M.SampQueryLB.Warm.Embed
  P2M.SampQueryLB.Lemma71
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Prop42.Grad ====================

section

/-!
# Gradients of `C²` functions

Generic facts used for the Hessian form `⟨v, D(grad W)(x) v⟩`: the gradient represents the
derivative, and the gradient of a `C²` function is differentiable.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Prop42

/-- A smooth map is of class `C²`. -/
lemma contDiff_two_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ 2 f := by
  have h2 := contDiff_infty.1 h 2
  exact_mod_cast h2

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma inner_gradient_eq (f : E → ℝ) (x v : E) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma isBoundedLinearMap_toDual_symm :
    IsBoundedLinearMap ℝ fun L : E →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ E).symm L where
  map_add a b := map_add _ a b
  map_smul c a := by simp
  bound := ⟨1, one_pos, fun a => by simp⟩

lemma differentiable_gradient {W : E → ℝ} (hW : ContDiff ℝ 2 W) :
    Differentiable ℝ (gradient W) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ W) := h1.differentiable (by norm_num)
  have h3 := (isBoundedLinearMap_toDual_symm (E := E)).differentiable.comp h2
  exact h3

end Chain

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Warm.Convex ====================

section

/-!
# Second differences of a potential with bounded Hessian

For `V ∈ C²(ℝ^d)` with `a I <= Hess V <= b I`,
`a ‖e‖² ≤ V(m + e) + V(m − e) − 2 V(m) ≤ b ‖e‖²`. With `a = 1` this is the strong convexity
`V((x + y)/2) ≤ (V(x) + V(y))/2 − ‖x − y‖²/8`, and with `b = 2` the bound
`V(x + h) + V(x − h) ≤ 2 V(x) + 2 ‖h‖²`. These are the two inputs of the marginal bounds in the
proof of Lemma 7.1 (Zhou, Suzuki, arXiv:2611.05813, §7.2, pp. 59–60).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC SampQueryLB.Dev.Prop42 OAI.LogConcaveSampling

variable {d : ℕ} {V : Point d → ℝ}

/-- **Second differences.** -/
theorem second_diff_bounds (hV : ContDiff ℝ 2 V) {a b : ℝ} (hH : HessianBetween V a b)
    (m e : Point d) :
    a * ‖e‖ ^ 2 ≤ V (m + e) + V (m - e) - 2 * V m ∧
      V (m + e) + V (m - e) - 2 * V m ≤ b * ‖e‖ ^ 2 := by
  have hVd : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hG := differentiable_gradient hV
  -- the two lines through `m`
  have hlp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => m + s • e) e t := fun t => by
    have h := ((hasDerivAt_id' t).smul_const e).const_add m
    rw [one_smul] at h
    exact h
  have hlm : ∀ t : ℝ, HasDerivAt (fun s : ℝ => m - s • e) (-e) t := fun t => by
    have h := ((hasDerivAt_id' t).smul_const e).const_sub m
    rw [one_smul] at h
    exact h
  -- first derivatives
  have h1p : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (m + s • e)) ⟪gradient V (m + t • e), e⟫ t :=
    fun t => by
      have h := (hVd (m + t • e)).hasFDerivAt.comp_hasDerivAt t (hlp t)
      rw [inner_gradient_eq]
      exact h
  have h1m : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (m - s • e)) (-⟪gradient V (m - t • e), e⟫) t :=
    fun t => by
      have h := (hVd (m - t • e)).hasFDerivAt.comp_hasDerivAt t (hlm t)
      rw [inner_gradient_eq, ← map_neg]
      exact h
  -- second derivatives
  have h2p : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪gradient V (m + s • e), e⟫)
      ⟪fderiv ℝ (gradient V) (m + t • e) e, e⟫ t := fun t => by
    have h := (hG (m + t • e)).hasFDerivAt.comp_hasDerivAt t (hlp t)
    have h' := h.inner ℝ (hasDerivAt_const t e)
    rw [inner_zero_right, zero_add] at h'
    exact h'
  have h2m : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪gradient V (m - s • e), e⟫)
      (-⟪fderiv ℝ (gradient V) (m - t • e) e, e⟫) t := fun t => by
    have h := (hG (m - t • e)).hasFDerivAt.comp_hasDerivAt t (hlm t)
    have h' := h.inner ℝ (hasDerivAt_const t e)
    rw [inner_zero_right, zero_add, map_neg, inner_neg_left] at h'
    exact h'
  -- the symmetrized function and its derivatives
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ → ℝ,
      D1 = fun s => ⟪gradient V (m + s • e), e⟫ - ⟪gradient V (m - s • e), e⟫ := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℝ → ℝ, D2 = fun s =>
      ⟪fderiv ℝ (gradient V) (m + s • e) e, e⟫ + ⟪fderiv ℝ (gradient V) (m - s • e) e, e⟫ :=
    ⟨_, rfl⟩
  have hGd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (m + s • e) + V (m - s • e)) (D1 t) t :=
    fun t => by
      have h := (h1p t).add (h1m t)
      rw [hD1]
      exact h
  have hD1d : ∀ t : ℝ, HasDerivAt D1 (D2 t) t := fun t => by
    have h := (h2p t).sub (h2m t)
    rw [sub_neg_eq_add] at h
    rw [hD1, hD2]
    exact h
  have hD10 : D1 0 = 0 := by
    rw [hD1]
    simp
  have hD2b : ∀ t : ℝ, 2 * (a * ‖e‖ ^ 2) ≤ D2 t ∧ D2 t ≤ 2 * (b * ‖e‖ ^ 2) := fun t => by
    have hp := hH (m + t • e) e
    have hm := hH (m - t • e) e
    rw [real_inner_comm] at hp hm
    rw [hD2]
    exact ⟨by linarith [hp.1, hm.1], by linarith [hp.2, hm.2]⟩
  -- a general comparison: if `c ≤ D2` everywhere then `G(1) - G(0) ≥ c / 2`
  have key : ∀ (σ c : ℝ), (∀ t, 0 ≤ σ * (D2 t - c)) →
      0 ≤ σ * ((V (m + e) + V (m - e)) - 2 * V m - c / 2) := by
    intro σ c hc
    have hψd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => σ * (D1 s - c * s)) (σ * (D2 t - c)) t :=
      fun t => by
        have h := ((hD1d t).sub ((hasDerivAt_id' t).const_mul c)).const_mul σ
        rw [mul_one] at h
        exact h
    have hψmono : Monotone (fun s : ℝ => σ * (D1 s - c * s)) :=
      monotone_of_deriv_nonneg (fun t => (hψd t).differentiableAt) (fun t => by
        rw [(hψd t).deriv]
        exact hc t)
    have hψ0 : σ * (D1 0 - c * 0) = 0 := by
      rw [hD10]
      ring
    have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * s ^ 2 / 2) (c * t) t := fun t => by
      have h := (((hasDerivAt_id' t).pow 2).const_mul c).div_const 2
      refine h.congr_deriv ?_
      simp
      ring
    have hhd : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => σ * (V (m + s • e) + V (m - s • e) - c * s ^ 2 / 2))
        (σ * (D1 t - c * t)) t := fun t => ((hGd t).sub (hsq t)).const_mul σ
    have hmono : MonotoneOn
        (fun s : ℝ => σ * (V (m + s • e) + V (m - s • e) - c * s ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt).continuousOn
        (fun t _ => (hhd t).differentiableAt.differentiableWithinAt) (fun t ht => by
          rw [(hhd t).deriv]
          rw [interior_Ici] at ht
          have h := hψmono (le_of_lt ht)
          have h' : σ * (D1 0 - c * 0) ≤ σ * (D1 t - c * t) := h
          rw [hψ0] at h'
          exact h')
    have hfin := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
    have hfin' : σ * (V (m + (0 : ℝ) • e) + V (m - (0 : ℝ) • e) - c * (0 : ℝ) ^ 2 / 2) ≤
        σ * (V (m + (1 : ℝ) • e) + V (m - (1 : ℝ) • e) - c * (1 : ℝ) ^ 2 / 2) := hfin
    rw [zero_smul, one_smul, add_zero, sub_zero] at hfin'
    have e1 : σ * (V m + V m - c * (0 : ℝ) ^ 2 / 2) = σ * (2 * V m) := by ring
    have e2 : σ * (V (m + e) + V (m - e) - c * (1 : ℝ) ^ 2 / 2) =
        σ * (V (m + e) + V (m - e) - 2 * V m - c / 2) + σ * (2 * V m) := by ring
    rw [e1, e2] at hfin'
    linarith
  constructor
  · have h := key 1 (2 * (a * ‖e‖ ^ 2)) (fun t => by
      have := (hD2b t).1
      linarith)
    linarith
  · have h := key (-1) (2 * (b * ‖e‖ ^ 2)) (fun t => by
      have := (hD2b t).2
      linarith)
    linarith

/-- Strong convexity at the midpoint. -/
theorem midpoint_le (hV : ContDiff ℝ 2 V) {b : ℝ} (hH : HessianBetween V 1 b) (x y : Point d) :
    V ((1 / 2 : ℝ) • (x + y)) ≤ (V x + V y) / 2 - ‖x - y‖ ^ 2 / 8 := by
  have h := (second_diff_bounds hV hH ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x - y))).1
  have e1 : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by
    rw [← smul_add]
    have : x + y + (x - y) = (2 : ℝ) • x := by
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  have e2 : (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (x - y) = y := by
    rw [← smul_sub]
    have : x + y - (x - y) = (2 : ℝ) • y := by
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  have e3 : ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow]
    norm_num
    ring
  rw [e1, e2, e3] at h
  linarith

/-- The upper second difference. -/
theorem sum_shift_le (hV : ContDiff ℝ 2 V) {a : ℝ} (hH : HessianBetween V a 2) (x h : Point d) :
    V (x + h) + V (x - h) ≤ 2 * V x + 2 * ‖h‖ ^ 2 := by
  have h2 := (second_diff_bounds hV hH x h).2
  linarith

end SampQueryLB.Dev.Warm

end

-- ==================== P2M.SampQueryLB.Warm.Slab ====================

section

/-!
# Translates of symmetric sets under an even target with `Hess V <= 2 I`

Zhou, Suzuki, arXiv:2611.05813, §7.2 (pp. 59–60), the bound `ρ(t) ≥ ρ(0) e^{-t²}` for the marginal
density, in the form of a comparison of probabilities: for an even potential `V` with
`Hess V <= 2 I`, a symmetric measurable set `T` and a vector `h`,

`π_V(T + h) ≥ e^{-‖h‖²} π_V(T)`.

Indeed `V(y + h) + V(y − h) ≤ 2 V(y) + 2 ‖h‖²` gives
`e^{-V(y)} ≤ e^{‖h‖²} (e^{-V(y+h)} + e^{-V(y−h)}) / 2`, and the two integrals over `T` on the right
are equal by the symmetry `y ↦ −y`. Applied to the open slab `{|⟨u, x⟩| < 1/2}` and its translates
by `k u`, `|k| ≤ 3`, which are disjoint, this gives
`π_V(|⟨u, x⟩| < 1/2) ≤ 1 / (1 + 2e^{-1} + 2e^{-4} + 2e^{-9}) ≤ 1/√π`.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {d : ℕ} {V : Point d → ℝ}

lemma measurable_gibbsDensity (hV : Continuous V) : Measurable (gibbsDensity V) :=
  (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal

lemma gibbs_apply (V : Point d → ℝ) {S : Set (Point d)} (hS : MeasurableSet S) :
    gibbs V S = (partition V)⁻¹ * ∫⁻ x in S, gibbsDensity V x := by
  unfold gibbs
  rw [Measure.smul_apply, withDensity_apply _ hS, smul_eq_mul]

/-- The total mass of a Gibbs measure is at most one. -/
lemma gibbs_univ_le_one (V : Point d → ℝ) : gibbs V Set.univ ≤ 1 := by
  unfold gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- **Translates of a symmetric set.** -/
theorem gibbs_translate_ge (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) {a : ℝ}
    (hH : HessianBetween V a 2) {T : Set (Point d)} (hT : MeasurableSet T)
    (hsym : ∀ x, x ∈ T → -x ∈ T) (h : Point d) :
    ENNReal.ofReal (Real.exp (-‖h‖ ^ 2)) * gibbs V T ≤ gibbs V {x | x - h ∈ T} := by
  have hVc : Continuous V := hV.continuous
  have hdm := measurable_gibbsDensity hVc
  have hTh : MeasurableSet {x : Point d | x - h ∈ T} := (measurable_id.sub_const h) hT
  -- the integral over the translate, written over `T`
  obtain ⟨Ap, hAp⟩ : ∃ Ap : ℝ≥0∞, Ap = ∫⁻ y, T.indicator (fun y => gibbsDensity V (y + h)) y :=
    ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ Am : ℝ≥0∞, Am = ∫⁻ y, T.indicator (fun y => gibbsDensity V (y - h)) y :=
    ⟨_, rfl⟩
  have htrans : ∫⁻ x in {x : Point d | x - h ∈ T}, gibbsDensity V x = Ap := by
    rw [← lintegral_indicator hTh, hAp,
      ← lintegral_add_right_eq_self (μ := (volume : Measure (Point d)))
        (fun x => ({x : Point d | x - h ∈ T}).indicator (gibbsDensity V) x) h]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ T
    · have hy' : y + h ∈ {x : Point d | x - h ∈ T} := by
        show y + h - h ∈ T
        rw [add_sub_cancel_right]
        exact hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y + h ∉ {x : Point d | x - h ∈ T} := by
        show ¬ (y + h - h ∈ T)
        rw [add_sub_cancel_right]
        exact hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hsym' : ∀ x, -x ∈ T → x ∈ T := fun x hx => by
    have := hsym (-x) hx
    rwa [neg_neg] at this
  have hAeq : Am = Ap := by
    rw [hAm, hAp, ← lintegral_neg_eq_self (μ := (volume : Measure (Point d)))
      (fun y => T.indicator (fun y => gibbsDensity V (y - h)) y)]
    refine lintegral_congr fun y => ?_
    have hd : gibbsDensity V (-y - h) = gibbsDensity V (y + h) := by
      unfold gibbsDensity
      rw [show -y - h = -(y + h) by abel, heven]
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem (hsym y hy), Set.indicator_of_mem hy, hd]
    · have hy' : -y ∉ T := fun hc => hy (hsym' y hc)
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  -- the pointwise inequality
  have hpt : ∀ y : Point d, 2 * T.indicator (gibbsDensity V) y ≤
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) *
        (T.indicator (fun y => gibbsDensity V (y + h)) y +
          T.indicator (fun y => gibbsDensity V (y - h)) y) := by
    intro y
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      unfold gibbsDensity
      have h2e : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-V y)) =
          ENNReal.ofReal (2 * Real.exp (-V y)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, h2e]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc := sum_shift_le hV hH y h
      obtain ⟨p, hp⟩ : ∃ p : ℝ, p = V (y + h) := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = V (y - h) := ⟨_, rfl⟩
      rw [← hp, ← hq] at hc ⊢
      -- AM-GM for the two exponentials
      have h1 : Real.exp (-p) = Real.exp (-p / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h2 : Real.exp (-q) = Real.exp (-q / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h3 : 2 * (Real.exp (-p / 2) * Real.exp (-q / 2)) ≤
          Real.exp (-p / 2) ^ 2 + Real.exp (-q / 2) ^ 2 := by
        have := sq_nonneg (Real.exp (-p / 2) - Real.exp (-q / 2))
        linarith [sub_sq (Real.exp (-p / 2)) (Real.exp (-q / 2))]
      have h4 : Real.exp (-V y) ≤ Real.exp (‖h‖ ^ 2) * (Real.exp (-p / 2) * Real.exp (-q / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      rw [h1, h2]
      have h5 : 0 < Real.exp (‖h‖ ^ 2) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left h3 h5.le]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp
  have hint : 2 * ∫⁻ x in T, gibbsDensity V x ≤ ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) * (Ap + Am) := by
    have hm1 : Measurable (T.indicator fun y => gibbsDensity V (y + h)) :=
      (hdm.comp (measurable_id.add_const h)).indicator hT
    rw [← lintegral_indicator hT, hAp, hAm, ← lintegral_add_left hm1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono hpt
  rw [hAeq] at hint
  -- conclude
  rw [gibbs_apply V hT, gibbs_apply V hTh, htrans]
  have hfin : ENNReal.ofReal (Real.exp (-‖h‖ ^ 2)) * ∫⁻ x in T, gibbsDensity V x ≤ Ap := by
    have e2 : Ap + Ap = 2 * Ap := (two_mul Ap).symm
    rw [e2, ← mul_assoc, mul_comm (ENNReal.ofReal _) 2, mul_assoc] at hint
    have h2 : (∫⁻ x in T, gibbsDensity V x) ≤ ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) * Ap :=
      (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 hint
    calc ENNReal.ofReal (Real.exp (-‖h‖ ^ 2)) * ∫⁻ x in T, gibbsDensity V x
        ≤ ENNReal.ofReal (Real.exp (-‖h‖ ^ 2)) * (ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) * Ap) :=
          mul_le_mul' le_rfl h2
      _ = Ap := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  calc ENNReal.ofReal (Real.exp (-‖h‖ ^ 2)) * ((partition V)⁻¹ * ∫⁻ x in T, gibbsDensity V x)
      = (partition V)⁻¹ * (ENNReal.ofReal (Real.exp (-‖h‖ ^ 2)) * ∫⁻ x in T, gibbsDensity V x) := by
        ring
    _ ≤ (partition V)⁻¹ * Ap := mul_le_mul' le_rfl hfin

/-! ## The central slab -/

/-- The open slab `{|⟨u, x⟩| < r}`. -/
def oslab (u : Point d) (r : ℝ) : Set (Point d) := {x | |⟪u, x⟫| < r}

lemma measurableSet_oslab (u : Point d) (r : ℝ) : MeasurableSet (oslab u r) :=
  (isOpen_lt (continuous_abs.comp (continuous_const.inner continuous_id))
    continuous_const).measurableSet

lemma neg_mem_oslab (u : Point d) (r : ℝ) (x : Point d) (hx : x ∈ oslab u r) : -x ∈ oslab u r := by
  show |⟪u, -x⟫| < r
  rw [inner_neg_right, abs_neg]
  exact hx

lemma mem_translate_oslab {u : Point d} (hu : ‖u‖ = 1) (r k : ℝ) (x : Point d) :
    x - k • u ∈ oslab u r ↔ |⟪u, x⟫ - k| < r := by
  show |⟪u, x - k • u⟫| < r ↔ _
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]

/-- A numerical bound: `√π ≤ 1 + 2e^{-1} + 2e^{-4} + 2e^{-9}`. -/
lemma sqrt_pi_le_theta :
    Real.sqrt Real.pi ≤ 1 + 2 * Real.exp (-1) + 2 * Real.exp (-4) + 2 * Real.exp (-9) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hr : (3678794 / 10000000 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    have : (3678794 : ℝ) * Real.exp 1 ≤ 3678794 * 2.7182818286 :=
      mul_le_mul_of_nonneg_left he.le (by norm_num)
    norm_num at this ⊢
    linarith
  have h4 : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h9 : Real.exp (-9) = Real.exp (-1) ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hr0 : (0 : ℝ) ≤ 3678794 / 10000000 := by norm_num
  have hr4 : (3678794 / 10000000 : ℝ) ^ 4 ≤ Real.exp (-1) ^ 4 := pow_le_pow_left₀ hr0 hr 4
  have hr9 : (3678794 / 10000000 : ℝ) ^ 9 ≤ Real.exp (-1) ^ 9 := pow_le_pow_left₀ hr0 hr 9
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [h4, h9, Real.sqrt_le_left (by positivity)]
  have hlow : (1 + 2 * (3678794 / 10000000 : ℝ) + 2 * (3678794 / 10000000 : ℝ) ^ 4 +
      2 * (3678794 / 10000000 : ℝ) ^ 9) ≤
      1 + 2 * Real.exp (-1) + 2 * Real.exp (-1) ^ 4 + 2 * Real.exp (-1) ^ 9 := by linarith
  have hsq : (3.1416 : ℝ) ≤ (1 + 2 * (3678794 / 10000000 : ℝ) +
      2 * (3678794 / 10000000 : ℝ) ^ 4 + 2 * (3678794 / 10000000 : ℝ) ^ 9) ^ 2 := by norm_num
  have hmono := pow_le_pow_left₀ (by positivity) hlow 2
  linarith

/-- **The central slab.** For an even potential with `Hess V <= 2 I` and a unit vector `u`,
`π_V(|⟨u, x⟩| < 1/2) ≤ 1/√π`. -/
theorem gibbs_oslab_half_le (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) {a : ℝ}
    (hH : HessianBetween V a 2) {u : Point d} (hu : ‖u‖ = 1) :
    gibbs V (oslab u (1 / 2)) ≤ ENNReal.ofReal (1 / Real.sqrt Real.pi) := by
  obtain ⟨T, hTdef⟩ : ∃ T : Set (Point d), T = oslab u (1 / 2) := ⟨_, rfl⟩
  have hT : MeasurableSet T := by
    rw [hTdef]
    exact measurableSet_oslab u _
  have hsym : ∀ x, x ∈ T → -x ∈ T := by
    rw [hTdef]
    exact neg_mem_oslab u _
  obtain ⟨Tk, hTk⟩ : ∃ Tk : ℤ → Set (Point d),
      Tk = fun k : ℤ => {x : Point d | x - (k : ℝ) • u ∈ T} := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, s = {-3, -2, -1, 0, 1, 2, 3} := ⟨_, rfl⟩
  have hmeasK : ∀ k : ℤ, MeasurableSet (Tk k) := fun k => by
    rw [hTk]
    exact (measurable_id.sub_const ((k : ℝ) • u)) hT
  have hdisj : (s : Set ℤ).PairwiseDisjoint Tk := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro x hxk hxl
    rw [hTk] at hxk hxl
    have h1 : |⟪u, x⟫ - (k : ℝ)| < 1 / 2 := by
      have := hxk
      rw [hTdef] at this
      exact (mem_translate_oslab hu _ _ x).1 this
    have h2 : |⟪u, x⟫ - (l : ℝ)| < 1 / 2 := by
      have := hxl
      rw [hTdef] at this
      exact (mem_translate_oslab hu _ _ x).1 this
    have h3 : |(k : ℝ) - l| < 1 := by
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : |k - l| < 1 := by exact_mod_cast h3
    exact hkl (by
      have := Int.abs_lt_one_iff.1 h4
      omega)
  have hlow : ∀ k : ℤ, ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2))) * gibbs V T ≤ gibbs V (Tk k) := by
    intro k
    have h := gibbs_translate_ge hV heven hH hT hsym ((k : ℝ) • u)
    have e : ‖(k : ℝ) • u‖ ^ 2 = (k : ℝ) ^ 2 := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    rw [e] at h
    rw [hTk]
    exact h
  have hsum : ∑ k ∈ s, gibbs V (Tk k) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj fun k _ => hmeasK k]
    exact (measure_mono (Set.subset_univ _)).trans (gibbs_univ_le_one V)
  have hsum2 : gibbs V T * ∑ k ∈ s, ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2))) ≤ 1 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hsum
    rw [mul_comm]
    exact hlow k
  have hval : ∑ k ∈ s, Real.exp (-((k : ℝ) ^ 2)) =
      1 + 2 * Real.exp (-1) + 2 * Real.exp (-4) + 2 * Real.exp (-9) := by
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    ring
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (Real.exp_pos _).le, hval] at hsum2
  have hpos : 0 < 1 + 2 * Real.exp (-1) + 2 * Real.exp (-4) + 2 * Real.exp (-9) := by positivity
  have h5 := ENNReal.le_inv_iff_mul_le.2 hsum2
  rw [← ENNReal.ofReal_inv_of_pos hpos] at h5
  rw [← hTdef]
  refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 Real.pi_pos) sqrt_pi_le_theta

end SampQueryLB.Dev.Warm

end

-- ==================== P2M.SampQueryLB.Warm.PL ====================

section

/-!
# Slabs under an even target with `Hess V >= I`: the Prékopa–Leindler inequality

Zhou, Suzuki, arXiv:2611.05813, §7.2 (pp. 59–60), the bound `ρ(t) ≤ ρ(0) e^{-t²/2}` for the
marginal density and its consequence `ρ(0) ≥ 1/√(2π)`, in the form of comparisons of
probabilities of slabs.

For a `C²` potential with `Hess V >= I`, `V((x+y)/2) ≤ (V(x) + V(y))/2 − ‖x − y‖²/8`, so the
Prékopa–Leindler inequality (R. J. Gardner, *The Brunn–Minkowski inequality*, Bull. Amer. Math.
Soc. 39 (2002), Theorem 4.2; the platform theorem `ConvexOptimization.prekopa_leindler`) gives,
for sets `A`, `B`, `C` with `(A + B)/2 ⊆ C` and `‖x − y‖²/8 ≥ κ` on `A × B`,
`√(∫_A e^{-V} ∫_B e^{-V}) ≤ e^{-κ} ∫_C e^{-V}`.

For the open slab `T = {|⟨u, x⟩| < δ/2}` and an even `V` this gives
`π_V(T + s u) ≤ exp(δ²/(8ε) − s²/(2(1+ε))) π_V(T)` for every `ε > 0`. Integrating over `s`
(the left side integrates to `δ`) gives `π_V(T) ≥ δ / (e^{δ²/(8ε)} √(2π(1+ε)))`.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {d : ℕ} {V : Point d → ℝ}

/-- **Prékopa–Leindler for three sets.** -/
theorem lintegral_density_sets_le (hV : ContDiff ℝ 2 V) {b : ℝ} (hH : HessianBetween V 1 b)
    {A B C : Set (Point d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) {κ : ℝ}
    (hmid : ∀ x ∈ A, ∀ y ∈ B, (1 / 2 : ℝ) • (x + y) ∈ C ∧ κ ≤ ‖x - y‖ ^ 2 / 8) :
    (∫⁻ x in A, gibbsDensity V x) ^ (1 / 2 : ℝ) * (∫⁻ x in B, gibbsDensity V x) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (-κ)) * ∫⁻ x in C, gibbsDensity V x := by
  have hdm := measurable_gibbsDensity hV.continuous
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hple : ∀ x y : EuclideanSpace ℝ (Fin d),
      A.indicator (gibbsDensity V) x ^ ((1 : ℝ) - 1 / 2) *
          B.indicator (gibbsDensity V) y ^ (1 / 2 : ℝ) ≤
        (fun z => ENNReal.ofReal (Real.exp (-κ)) * C.indicator (gibbsDensity V) z)
          (((1 : ℝ) - 1 / 2) • x + (1 / 2 : ℝ) • y) := by
    intro x y
    rw [e]
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · obtain ⟨hm, hκ⟩ := hmid x hx y hy
        have hmp : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := (smul_add _ _ _).symm
        have hc := midpoint_le hV hH x y
        show A.indicator (gibbsDensity V) x ^ (1 / 2 : ℝ) *
            B.indicator (gibbsDensity V) y ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.exp (-κ)) *
            C.indicator (gibbsDensity V) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
        rw [hmp, Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hm]
        unfold gibbsDensity
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
          ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
      · show A.indicator (gibbsDensity V) x ^ (1 / 2 : ℝ) *
            B.indicator (gibbsDensity V) y ^ (1 / 2 : ℝ) ≤ _
        rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
        exact bot_le
    · show A.indicator (gibbsDensity V) x ^ (1 / 2 : ℝ) *
          B.indicator (gibbsDensity V) y ^ (1 / 2 : ℝ) ≤ _
      rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
      exact bot_le
  have hPL := ConvexOptimization.prekopa_leindler (n := d) (1 / 2) (by norm_num) (by norm_num)
    (A.indicator (gibbsDensity V)) (B.indicator (gibbsDensity V))
    (fun z => ENNReal.ofReal (Real.exp (-κ)) * C.indicator (gibbsDensity V) z)
    (hdm.indicator hA) (hdm.indicator hB) ((hdm.indicator hC).const_mul _) hple
  rw [e, lintegral_indicator hA, lintegral_indicator hB,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hC] at hPL
  exact hPL

/-- The hard direction for translates of an open slab. -/
theorem gibbs_slab_translate_le (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) {b : ℝ}
    (hH : HessianBetween V 1 b) {u : Point d} (hu : ‖u‖ = 1) {δ ε : ℝ} (hε : 0 < ε)
    (s : ℝ) :
    gibbs V {x | x - s • u ∈ oslab u (δ / 2)} ≤
      ENNReal.ofReal (Real.exp (δ ^ 2 / (8 * ε) - s ^ 2 / (2 * (1 + ε)))) *
        gibbs V (oslab u (δ / 2)) := by
  obtain ⟨T, hTdef⟩ : ∃ T : Set (Point d), T = oslab u (δ / 2) := ⟨_, rfl⟩
  have hT : MeasurableSet T := by
    rw [hTdef]
    exact measurableSet_oslab u _
  obtain ⟨A, hAdef⟩ : ∃ A : Set (Point d), A = {x | x - s • u ∈ T} := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Point d), B = {x | x + s • u ∈ T} := ⟨_, rfl⟩
  have hA : MeasurableSet A := by
    rw [hAdef]
    exact (measurable_id.sub_const (s • u)) hT
  have hB : MeasurableSet B := by
    rw [hBdef]
    exact (measurable_id.add_const (s • u)) hT
  have hmemA : ∀ x, x ∈ A ↔ |⟪u, x⟫ - s| < δ / 2 := fun x => by
    rw [hAdef, hTdef]
    exact mem_translate_oslab hu _ _ x
  have hmemB : ∀ x, x ∈ B ↔ |⟪u, x⟫ + s| < δ / 2 := fun x => by
    rw [hBdef, hTdef]
    have h := mem_translate_oslab hu (δ / 2) (-s) x
    rw [neg_smul, sub_neg_eq_add, sub_neg_eq_add] at h
    exact h
  have hmemT : ∀ x, x ∈ T ↔ |⟪u, x⟫| < δ / 2 := fun x => by
    rw [hTdef]
    rfl
  -- the symmetry `B = −A`
  have hBA : ∫⁻ x in B, gibbsDensity V x = ∫⁻ x in A, gibbsDensity V x := by
    rw [← lintegral_indicator hB, ← lintegral_indicator hA,
      ← lintegral_neg_eq_self (μ := (volume : Measure (Point d)))
        (fun x => B.indicator (gibbsDensity V) x)]
    refine lintegral_congr fun x => ?_
    have hd : gibbsDensity V (-x) = gibbsDensity V x := by
      unfold gibbsDensity
      rw [heven]
    have hiff : -x ∈ B ↔ x ∈ A := by
      rw [hmemB, hmemA, inner_neg_right]
      have e1 : -⟪u, x⟫ + s = -(⟪u, x⟫ - s) := by ring
      rw [e1, abs_neg]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem (hiff.2 hx), Set.indicator_of_mem hx, hd]
    · rw [Set.indicator_of_notMem (fun hc => hx (hiff.1 hc)), Set.indicator_of_notMem hx]
  -- the midpoint condition
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = s ^ 2 / (2 * (1 + ε)) - δ ^ 2 / (8 * ε) := ⟨_, rfl⟩
  have hmid : ∀ x ∈ A, ∀ y ∈ B, (1 / 2 : ℝ) • (x + y) ∈ T ∧ κ ≤ ‖x - y‖ ^ 2 / 8 := by
    intro x hx y hy
    have hx' := abs_lt.1 ((hmemA x).1 hx)
    have hy' := abs_lt.1 ((hmemB y).1 hy)
    constructor
    · rw [hmemT, real_inner_smul_right, inner_add_right, abs_lt]
      constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    · obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ⟪u, x⟫ - s - (⟪u, y⟫ + s) := ⟨_, rfl⟩
      have hwδ : w ^ 2 ≤ δ ^ 2 := by
        have h1 : |w| ≤ |δ| := by
          rw [hw]
          have hδ0 : 0 ≤ δ := by linarith [hx'.1, hx'.2]
          rw [abs_of_nonneg hδ0, abs_le]
          constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
        exact sq_le_sq.2 h1
      have hin : ⟪u, x - y⟫ = 2 * s + w := by
        rw [inner_sub_right, hw]
        ring
      have hcs : (2 * s + w) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [← hin]
        have h1 := abs_real_inner_le_norm u (x - y)
        rw [hu, one_mul] at h1
        have h2 : |⟪u, x - y⟫| ≤ |‖x - y‖| := by
          rw [abs_of_nonneg (norm_nonneg _)]
          exact h1
        exact sq_le_sq.2 h2
      have hyoung : 4 * s ^ 2 / (1 + ε) - w ^ 2 / ε ≤ (2 * s + w) ^ 2 := by
        have h1ε : 0 < 1 + ε := by linarith
        have hid : (2 * s + w) ^ 2 - (4 * s ^ 2 / (1 + ε) - w ^ 2 / ε) =
            (2 * s * ε + w * (1 + ε)) ^ 2 / (ε * (1 + ε)) := by
          field_simp
          ring
        have hnn : 0 ≤ (2 * s * ε + w * (1 + ε)) ^ 2 / (ε * (1 + ε)) := by positivity
        linarith
      have hwε : w ^ 2 / ε ≤ δ ^ 2 / ε := div_le_div_of_nonneg_right hwδ hε.le
      rw [hκ]
      have e1 : s ^ 2 / (2 * (1 + ε)) - δ ^ 2 / (8 * ε) =
          (4 * s ^ 2 / (1 + ε) - δ ^ 2 / ε) / 8 := by
        have h1ε : (1 + ε) ≠ 0 := by linarith
        field_simp
        ring
      rw [e1]
      linarith
  have hPL := lintegral_density_sets_le hV hH hA hB hT hmid
  rw [hBA, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at hPL
  have e2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [e2, ENNReal.rpow_one] at hPL
  have hexp : -κ = δ ^ 2 / (8 * ε) - s ^ 2 / (2 * (1 + ε)) := by
    rw [hκ]
    ring
  rw [hexp] at hPL
  rw [← hTdef, ← hAdef, gibbs_apply V hA, gibbs_apply V hT]
  calc (partition V)⁻¹ * ∫⁻ x in A, gibbsDensity V x
      ≤ (partition V)⁻¹ * (ENNReal.ofReal (Real.exp (δ ^ 2 / (8 * ε) - s ^ 2 / (2 * (1 + ε)))) *
          ∫⁻ x in T, gibbsDensity V x) := mul_le_mul' le_rfl hPL
    _ = ENNReal.ofReal (Real.exp (δ ^ 2 / (8 * ε) - s ^ 2 / (2 * (1 + ε)))) *
          ((partition V)⁻¹ * ∫⁻ x in T, gibbsDensity V x) := by ring

/-- The translates of a slab of width `δ` have total mass `δ`. -/
theorem lintegral_gibbs_translates (hprob : IsProbabilityMeasure (gibbs V)) {u : Point d}
    (hu : ‖u‖ = 1) (δ : ℝ) :
    ∫⁻ s : ℝ, gibbs V {x | x - s • u ∈ oslab u (δ / 2)} = ENNReal.ofReal δ := by
  obtain ⟨W, hW⟩ : ∃ W : Set (ℝ × Point d), W = {q | |⟪u, q.2⟫ - q.1| < δ / 2} := ⟨_, rfl⟩
  have hWm : MeasurableSet W := by
    rw [hW]
    exact (isOpen_lt (continuous_abs.comp
      ((continuous_const.inner continuous_snd).sub continuous_fst)) continuous_const).measurableSet
  have hF : Measurable (W.indicator fun _ : ℝ × Point d => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hWm
  have h1 : ∀ s : ℝ, gibbs V {x | x - s • u ∈ oslab u (δ / 2)} =
      ∫⁻ x, W.indicator (fun _ : ℝ × Point d => (1 : ℝ≥0∞)) (s, x) ∂gibbs V := by
    intro s
    have hset : MeasurableSet {x : Point d | x - s • u ∈ oslab u (δ / 2)} :=
      (measurable_id.sub_const (s • u)) (measurableSet_oslab u _)
    rw [← lintegral_indicator_one hset]
    refine lintegral_congr fun x => ?_
    have hiff : x ∈ {x : Point d | x - s • u ∈ oslab u (δ / 2)} ↔ (s, x) ∈ W := by
      rw [hW]
      exact mem_translate_oslab hu _ _ x
    by_cases hx : x ∈ {x : Point d | x - s • u ∈ oslab u (δ / 2)}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.1 hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hc => hx (hiff.2 hc))]
  have hm : AEMeasurable (Function.uncurry fun (s : ℝ) (x : Point d) =>
      W.indicator (fun _ : ℝ × Point d => (1 : ℝ≥0∞)) (s, x))
      ((volume : Measure ℝ).prod (gibbs V)) := hF.aemeasurable
  rw [lintegral_congr h1, lintegral_lintegral_swap hm]
  have h2 : ∀ x : Point d, ∫⁻ s : ℝ, W.indicator (fun _ : ℝ × Point d => (1 : ℝ≥0∞)) (s, x) =
      ENNReal.ofReal δ := by
    intro x
    have hset : (fun s : ℝ => W.indicator (fun _ : ℝ × Point d => (1 : ℝ≥0∞)) (s, x)) =
        (Set.Ioo (⟪u, x⟫ - δ / 2) (⟪u, x⟫ + δ / 2)).indicator fun _ => (1 : ℝ≥0∞) := by
      funext s
      have hiff : (s, x) ∈ W ↔ s ∈ Set.Ioo (⟪u, x⟫ - δ / 2) (⟪u, x⟫ + δ / 2) := by
        rw [hW, Set.mem_Ioo]
        show |⟪u, x⟫ - s| < δ / 2 ↔ _
        rw [abs_lt]
        constructor
        · intro h
          exact ⟨by linarith [h.2], by linarith [h.1]⟩
        · intro h
          exact ⟨by linarith [h.2], by linarith [h.1]⟩
      by_cases hs : (s, x) ∈ W
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hiff.1 hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun hc => hs (hiff.2 hc))]
    rw [hset, lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul,
      Real.volume_Ioo]
    congr 1
    ring
  rw [lintegral_congr h2, lintegral_const, measure_univ, mul_one]

/-- The Gaussian weight of the hard direction integrates to `e^{δ²/(8ε)} √(2π(1+ε))`. -/
lemma lintegral_gauss_weight (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (δ ^ 2 / (8 * ε) - s ^ 2 / (2 * (1 + ε)))) =
      ENNReal.ofReal (Real.exp (δ ^ 2 / (8 * ε)) * Real.sqrt (2 * Real.pi * (1 + ε))) := by
  have h1ε : 0 < 1 + ε := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (2 * (1 + ε)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    positivity
  have hfun : ∀ s : ℝ, Real.exp (δ ^ 2 / (8 * ε) - s ^ 2 / (2 * (1 + ε))) =
      Real.exp (δ ^ 2 / (8 * ε)) * Real.exp (-b * s ^ 2) := fun s => by
    rw [← Real.exp_add, hb]
    congr 1
    ring
  have hint : Integrable (fun s : ℝ => Real.exp (δ ^ 2 / (8 * ε)) * Real.exp (-b * s ^ 2)) :=
    (integrable_exp_neg_mul_sq hb0).const_mul _
  simp only [hfun]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun s => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_const_mul, integral_gaussian]
  have e : Real.pi / b = 2 * Real.pi * (1 + ε) := by
    rw [hb]
    field_simp
  rw [e]

/-- **The thin central slab.** -/
theorem gibbs_thin_slab_ge (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) {b : ℝ}
    (hH : HessianBetween V 1 b) (hprob : IsProbabilityMeasure (gibbs V)) {u : Point d}
    (hu : ‖u‖ = 1) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal δ ≤
      ENNReal.ofReal (Real.exp (δ ^ 2 / (8 * ε)) * Real.sqrt (2 * Real.pi * (1 + ε))) *
        gibbs V (oslab u (δ / 2)) := by
  rw [← lintegral_gibbs_translates hprob hu δ, ← lintegral_gauss_weight δ hε,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  exact lintegral_mono fun s => gibbs_slab_translate_le hV heven hH hu hε s

/-! ## The slab `{|⟨u, x⟩| ≤ 7/25}` -/

lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x)]
  have h2 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h3 : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
  have h4 : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) ≤ (1 - x + x ^ 2 / 2) * Real.exp x :=
    mul_le_mul_of_nonneg_left h1 h2
  have h5 : 0 ≤ x ^ 4 / 4 := by positivity
  linarith

/-- The numerical comparison behind the slab bound. -/
lemma slab_numeric :
    2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi) ≤
      4263 / 625 * (2 / 25) /
        (Real.exp ((2 / 25 : ℝ) ^ 2 / (8 * (1 / 25))) * Real.sqrt (2 * Real.pi * (1 + 1 / 25))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 hpi
  have hsplit : Real.sqrt (2 * Real.pi * (1 + 1 / 25)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (26 / 25) := by
    rw [← Real.sqrt_mul hpi.le]
    norm_num
  have hs26 : Real.sqrt (26 / 25) ≤ 10199 / 10000 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hs26' : 0 < Real.sqrt (26 / 25) := Real.sqrt_pos.2 (by norm_num)
  have he : Real.exp (-(7 / 25 : ℝ) ^ 2) * Real.exp ((2 / 25 : ℝ) ^ 2 / (8 * (1 / 25))) =
      Real.exp (-(73 / 1250)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hq := exp_neg_le_quadratic (by norm_num : (0 : ℝ) ≤ 73 / 1250)
  rw [hsplit, div_le_div_iff₀ hs (by positivity)]
  have hmain : 2 * (7 / 25) * (Real.exp (-(7 / 25 : ℝ) ^ 2) *
      Real.exp ((2 / 25 : ℝ) ^ 2 / (8 * (1 / 25)))) * Real.sqrt (26 / 25) ≤
      4263 / 625 * (2 / 25) := by
    rw [he]
    have h1 : Real.exp (-(73 / 1250)) * Real.sqrt (26 / 25) ≤
        (1 - 73 / 1250 + (73 / 1250) ^ 2 / 2) * (10199 / 10000) :=
      mul_le_mul hq hs26 hs26'.le (by norm_num)
    have h2 : (2 : ℝ) * (7 / 25) * ((1 - 73 / 1250 + (73 / 1250) ^ 2 / 2) * (10199 / 10000)) ≤
        4263 / 625 * (2 / 25) := by norm_num
    calc 2 * (7 / 25) * Real.exp (-(73 / 1250)) * Real.sqrt (26 / 25)
        = 2 * (7 / 25) * (Real.exp (-(73 / 1250)) * Real.sqrt (26 / 25)) := by ring
      _ ≤ 2 * (7 / 25) * ((1 - 73 / 1250 + (73 / 1250) ^ 2 / 2) * (10199 / 10000)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4263 / 625 * (2 / 25) := h2
  calc 2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) *
        (Real.exp ((2 / 25 : ℝ) ^ 2 / (8 * (1 / 25))) *
          (Real.sqrt (2 * Real.pi) * Real.sqrt (26 / 25)))
      = 2 * (7 / 25) * (Real.exp (-(7 / 25 : ℝ) ^ 2) *
          Real.exp ((2 / 25 : ℝ) ^ 2 / (8 * (1 / 25)))) * Real.sqrt (26 / 25) *
          Real.sqrt (2 * Real.pi) := by ring
    _ ≤ 4263 / 625 * (2 / 25) * Real.sqrt (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hmain hs.le

/-- `0.206 < a_b` for `b = 7/25`. -/
lemma slab_const_gt :
    (0.206 : ℝ) < 2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 hpi
  have hs2 : Real.sqrt (2 * Real.pi) ≤ 250664 / 100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d4
    norm_num at this ⊢
    linarith
  have he : (1 - 49 / 2500 : ℝ) ^ 4 ≤ Real.exp (-(7 / 25 : ℝ) ^ 2) := by
    have h1 : Real.exp (-(7 / 25 : ℝ) ^ 2) = Real.exp (-(49 / 2500)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h1]
    have h2 := Real.add_one_le_exp (-(49 / 2500 : ℝ))
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [lt_div_iff₀ hs]
  have h3 : (0.206 : ℝ) * Real.sqrt (2 * Real.pi) ≤ 0.206 * (250664 / 100000) :=
    mul_le_mul_of_nonneg_left hs2 (by norm_num)
  have h4 : (0.206 : ℝ) * (250664 / 100000) < 2 * (7 / 25) * (1 - 49 / 2500) ^ 4 := by norm_num
  have h5 : 2 * (7 / 25) * (1 - 49 / 2500 : ℝ) ^ 4 ≤
      2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left he (by norm_num)
  linarith

/-- **The slab of half-width `7/25`.** For an even potential with `I <= Hess V <= 2 I`,
`π_V(|⟨u, x⟩| ≤ b) ≥ 2 b e^{-b²} / √(2π)` with `b = 7/25`. -/
theorem gibbs_cslab_ge (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (hprob : IsProbabilityMeasure (gibbs V)) {u : Point d}
    (hu : ‖u‖ = 1) :
    ENNReal.ofReal (2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi)) ≤
      gibbs V {x | |⟪u, x⟫| ≤ 7 / 25} := by
  obtain ⟨T, hTdef⟩ : ∃ T : Set (Point d), T = oslab u ((2 / 25 : ℝ) / 2) := ⟨_, rfl⟩
  have hT : MeasurableSet T := by
    rw [hTdef]
    exact measurableSet_oslab u _
  have hsym : ∀ x, x ∈ T → -x ∈ T := by
    rw [hTdef]
    exact neg_mem_oslab u _
  obtain ⟨Tk, hTk⟩ : ∃ Tk : ℤ → Set (Point d),
      Tk = fun k : ℤ => {x : Point d | x - ((k : ℝ) * (2 / 25)) • u ∈ T} := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, s = {-3, -2, -1, 0, 1, 2, 3} := ⟨_, rfl⟩
  have hmemK : ∀ (k : ℤ) (x : Point d), x ∈ Tk k ↔ |⟪u, x⟫ - (k : ℝ) * (2 / 25)| < 1 / 25 := by
    intro k x
    rw [hTk]
    show x - ((k : ℝ) * (2 / 25)) • u ∈ T ↔ _
    rw [hTdef, mem_translate_oslab hu]
    norm_num
  have hmeasK : ∀ k : ℤ, MeasurableSet (Tk k) := fun k => by
    rw [hTk]
    exact (measurable_id.sub_const (((k : ℝ) * (2 / 25)) • u)) hT
  have hdisj : (s : Set ℤ).PairwiseDisjoint Tk := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro x hxk hxl
    have h1 := abs_lt.1 ((hmemK k x).1 hxk)
    have h2 := abs_lt.1 ((hmemK l x).1 hxl)
    have h3 : |(k : ℝ) - l| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : |k - l| < 1 := by exact_mod_cast h3
    exact hkl (by
      have := Int.abs_lt_one_iff.1 h4
      omega)
  have hsub : (Set.iUnion fun k : ℤ => Set.iUnion fun (_ : k ∈ s) => Tk k) ⊆
      {x : Point d | |⟪u, x⟫| ≤ 7 / 25} := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hks, hxk⟩ := Set.mem_iUnion.1 hk
    have h1 := abs_lt.1 ((hmemK k x).1 hxk)
    have hk3 : -3 ≤ k ∧ k ≤ 3 := by
      rw [hs] at hks
      simp only [Finset.mem_insert, Finset.mem_singleton] at hks
      omega
    have hk3a : (-3 : ℝ) ≤ k := by exact_mod_cast hk3.1
    have hk3b : (k : ℝ) ≤ 3 := by exact_mod_cast hk3.2
    show |⟪u, x⟫| ≤ 7 / 25
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hlow : ∀ k : ℤ, ENNReal.ofReal (Real.exp (-(((k : ℝ) * (2 / 25)) ^ 2))) * gibbs V T ≤
      gibbs V (Tk k) := by
    intro k
    have h := gibbs_translate_ge hV heven hH hT hsym (((k : ℝ) * (2 / 25)) • u)
    have e : ‖((k : ℝ) * (2 / 25)) • u‖ ^ 2 = ((k : ℝ) * (2 / 25)) ^ 2 := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    rw [e] at h
    rw [hTk]
    exact h
  have hsum : ∑ k ∈ s, gibbs V (Tk k) ≤ gibbs V {x : Point d | |⟪u, x⟫| ≤ 7 / 25} := by
    rw [← measure_biUnion_finset hdisj fun k _ => hmeasK k]
    exact measure_mono hsub
  have hsum2 : gibbs V T * ∑ k ∈ s, ENNReal.ofReal (Real.exp (-(((k : ℝ) * (2 / 25)) ^ 2))) ≤
      gibbs V {x : Point d | |⟪u, x⟫| ≤ 7 / 25} := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hsum
    rw [mul_comm]
    exact hlow k
  have hval : (4263 / 625 : ℝ) ≤ ∑ k ∈ s, Real.exp (-(((k : ℝ) * (2 / 25)) ^ 2)) := by
    have hterm : ∀ k : ℤ, 1 - ((k : ℝ) * (2 / 25)) ^ 2 ≤ Real.exp (-(((k : ℝ) * (2 / 25)) ^ 2)) :=
      fun k => by
        have := Real.add_one_le_exp (-(((k : ℝ) * (2 / 25)) ^ 2))
        linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ => hterm k)
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (Real.exp_pos _).le] at hsum2
  -- the thin slab
  have hthin := gibbs_thin_slab_ge hV heven hH hprob hu (2 / 25) (by norm_num : (0 : ℝ) < 1 / 25)
  rw [← hTdef] at hthin
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.exp ((2 / 25 : ℝ) ^ 2 / (8 * (1 / 25))) *
      Real.sqrt (2 * Real.pi * (1 + 1 / 25)) := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    have : (0 : ℝ) < 2 * Real.pi * (1 + 1 / 25) := by positivity
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 this)
  rw [← hG] at hthin
  have hTlow : ENNReal.ofReal ((2 / 25) / G) ≤ gibbs V T := by
    rw [ENNReal.ofReal_div_of_pos hG0]
    exact ENNReal.div_le_of_le_mul' hthin
  calc ENNReal.ofReal (2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi))
      ≤ ENNReal.ofReal (4263 / 625 * (2 / 25) / G) := by
        rw [hG]
        exact ENNReal.ofReal_le_ofReal slab_numeric
    _ = ENNReal.ofReal ((2 / 25) / G) * ENNReal.ofReal (4263 / 625) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ gibbs V T * ENNReal.ofReal (∑ k ∈ s, Real.exp (-(((k : ℝ) * (2 / 25)) ^ 2))) :=
        mul_le_mul' hTlow (ENNReal.ofReal_le_ofReal hval)
    _ ≤ gibbs V {x : Point d | |⟪u, x⟫| ≤ 7 / 25} := hsum2

end SampQueryLB.Dev.Warm

end

-- ==================== P2M.SampQueryLB.Prop42.Minimizer ====================

section

/-!
# The minimizer and the mean of an even strongly convex potential

Zhou, Suzuki, arXiv:2611.05813, Proposition 4.2 (2), last sentence (p. 29): from
`I <= Hess V` and Lemma 4.1 (2), `grad V(0) = 0` and `V` is even, hence
`V(x) ≥ V(0) + ‖x‖²/2`, `0` is the unique minimizer, `∫ ‖x‖ dπ < ∞` and `∫ x dπ = 0`.

For a `C²` even function `V` with `⟨v, D(grad V)(x) v⟩ ≥ ‖v‖²`:

* the gradient at `0` vanishes (an even function);
* along a ray, `t ↦ ⟨grad V(t x), x⟩ - t ‖x‖²` is nondecreasing and vanishes at `0`, so
  `t ↦ V(t x) - t² ‖x‖²/2` is nondecreasing on `[0, ∞)`;
* `e^{-V(x)} ‖x‖ ≤ e^{-V(0)} e^{-‖x‖²/4}`, which is integrable, and `x ↦ e^{-V(x)} x` is odd.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {d : ℕ} {V : Point d → ℝ}

/-- The gradient of an even differentiable function vanishes at the origin. -/
lemma gradient_zero_of_even (hV : Differentiable ℝ V) (heven : ∀ x, V (-x) = V x) :
    gradient V 0 = 0 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_eq, inner_zero_left]
  have hneg : HasFDerivAt (fun x : Point d => -x) (-ContinuousLinearMap.id ℝ (Point d)) 0 :=
    (hasFDerivAt_id (0 : Point d)).neg
  have hV0 : HasFDerivAt V (fderiv ℝ V 0) (-(0 : Point d)) := by
    rw [neg_zero]
    exact (hV 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Point d => V (-x))
      ((fderiv ℝ V 0).comp (-ContinuousLinearMap.id ℝ (Point d))) 0 := hV0.comp 0 hneg
  have h2 : (fun x : Point d => V (-x)) = V := funext heven
  rw [h2] at h1
  have h3 := h1.unique (hV 0).hasFDerivAt
  have h4 : (fderiv ℝ V 0).comp (-ContinuousLinearMap.id ℝ (Point d)) w = fderiv ℝ V 0 w := by
    rw [h3]
  have h5 : (fderiv ℝ V 0).comp (-ContinuousLinearMap.id ℝ (Point d)) w = -(fderiv ℝ V 0 w) := by
    show fderiv ℝ V 0 (-w) = _
    rw [map_neg]
  linarith

/-- `V(x) ≥ V(0) + ‖x‖²/2` for an even `C²` function with `Hess V >= I`. -/
theorem quad_growth (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (x : Point d) : V 0 + ‖x‖ ^ 2 / 2 ≤ V x := by
  have hVd : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hG := differentiable_gradient hV
  have hg0 := gradient_zero_of_even hVd heven
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • x) x t := fun t => by
    have h := (hasDerivAt_id' t).smul_const x
    rw [one_smul] at h
    exact h
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (s • x)) ⟪gradient V (t • x), x⟫ t := fun t => by
    have h := (hVd (t • x)).hasFDerivAt.comp_hasDerivAt t (hline t)
    rw [inner_gradient_eq]
    exact h
  have h2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪gradient V (s • x), x⟫)
      ⟪fderiv ℝ (gradient V) (t • x) x, x⟫ t := fun t => by
    have h := (hG (t • x)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h' := h.inner ℝ (hasDerivAt_const t x)
    rw [inner_zero_right, zero_add] at h'
    exact h'
  have hψd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪gradient V (s • x), x⟫ - s * ‖x‖ ^ 2)
      (⟪fderiv ℝ (gradient V) (t • x) x, x⟫ - ‖x‖ ^ 2) t := fun t => by
    have h := (h2 t).sub ((hasDerivAt_id' t).mul_const (‖x‖ ^ 2))
    rw [one_mul] at h
    exact h
  have hψmono : Monotone (fun s : ℝ => ⟪gradient V (s • x), x⟫ - s * ‖x‖ ^ 2) :=
    monotone_of_deriv_nonneg (fun t => (hψd t).differentiableAt) (fun t => by
      rw [(hψd t).deriv]
      have h := (hH (t • x) x).1
      rw [real_inner_comm] at h
      linarith)
  have hψ0 : ⟪gradient V ((0 : ℝ) • x), x⟫ - (0 : ℝ) * ‖x‖ ^ 2 = 0 := by
    rw [zero_smul, hg0, inner_zero_left, zero_mul, sub_zero]
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2 * ‖x‖ ^ 2) (t * ‖x‖ ^ 2) t := fun t => by
    have h := (((hasDerivAt_id' t).pow 2).div_const 2).mul_const (‖x‖ ^ 2)
    refine h.congr_deriv ?_
    simp
  have hhd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (s • x) - s ^ 2 / 2 * ‖x‖ ^ 2)
      (⟪gradient V (t • x), x⟫ - t * ‖x‖ ^ 2) t := fun t => (h1 t).sub (hsq t)
  have hmono : MonotoneOn (fun s : ℝ => V (s • x) - s ^ 2 / 2 * ‖x‖ ^ 2) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt).continuousOn
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt) (fun t ht => by
        rw [(hhd t).deriv]
        rw [interior_Ici] at ht
        have h := hψmono (le_of_lt ht)
        have h' : ⟪gradient V ((0 : ℝ) • x), x⟫ - (0 : ℝ) * ‖x‖ ^ 2 ≤
            ⟪gradient V (t • x), x⟫ - t * ‖x‖ ^ 2 := h
        rw [hψ0] at h'
        exact h')
  have hfin := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  have hfin' : V ((0 : ℝ) • x) - (0 : ℝ) ^ 2 / 2 * ‖x‖ ^ 2 ≤
      V ((1 : ℝ) • x) - (1 : ℝ) ^ 2 / 2 * ‖x‖ ^ 2 := hfin
  rw [zero_smul, one_smul] at hfin'
  linarith

/-- `0` is the unique minimizer. -/
theorem lt_of_ne_zero (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) {x : Point d} (hx : x ≠ 0) : V 0 < V x := by
  have h := quad_growth hV heven hH x
  have h2 : 0 < ‖x‖ ^ 2 / 2 := by
    have h3 := norm_pos_iff.2 hx
    positivity
  linarith

lemma integrable_gauss_quarter : Integrable (fun x : Point d => Real.exp (-(1 / 4) * ‖x‖ ^ 2)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Point d)
    (b := (1 / 4 : Complex)) (by norm_num) 0 0
  refine hc.norm.congr (Filter.Eventually.of_forall fun v => ?_)
  show ‖Complex.exp (-(1 / 4 : Complex) * (‖v‖ : Complex) ^ 2 + 0 * ((⟪(0 : Point d), v⟫ : ℝ) : Complex))‖ = _
  rw [Complex.norm_exp]
  congr 1
  rw [zero_mul, add_zero, ← Complex.ofReal_pow]
  have e : (-(1 / 4 : Complex) * ((‖v‖ ^ 2 : ℝ) : Complex)) = ((-(1 / 4) * ‖v‖ ^ 2 : ℝ) : Complex) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re]

/-- `x ↦ e^{-V(x)} x` is integrable. -/
lemma integrable_exp_neg_smul (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) : Integrable (fun x : Point d => Real.exp (-V x) • x) volume := by
  have hq := quad_growth hV heven hH
  have hVc : Continuous V := hV.continuous
  have hcont : Continuous fun x : Point d => Real.exp (-V x) • x :=
    (Real.continuous_exp.comp hVc.neg).smul continuous_id
  have hmaj : Integrable (fun x : Point d =>
      Real.exp (-V 0) * Real.exp (-(1 / 4) * ‖x‖ ^ 2)) volume :=
    integrable_gauss_quarter.const_mul _
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := hq x
  have h2 : Real.exp (-V x) ≤ Real.exp (-V 0) * Real.exp (-(‖x‖ ^ 2 / 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 4) := by
    have h := Real.add_one_le_exp (‖x‖ ^ 2 / 4)
    have h5 := sq_nonneg (‖x‖ - 2)
    have e : (‖x‖ - 2) ^ 2 = ‖x‖ ^ 2 - 4 * ‖x‖ + 4 := by ring
    rw [e] at h5
    linarith
  have h4 : Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖ ≤ Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
    calc Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖
        ≤ Real.exp (-(‖x‖ ^ 2 / 2)) * Real.exp (‖x‖ ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc Real.exp (-V x) * ‖x‖
      ≤ Real.exp (-V 0) * Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ Real.exp (-V 0) * Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

/-- The partition function is positive. -/
lemma partition_ne_zero (hVc : Continuous V) : partition V ≠ 0 := by
  have hdm : Measurable (gibbsDensity V) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hVc.measurable.neg)
  have hpos : 0 < ∫⁻ x, gibbsDensity V x ∂(volume : Measure (Point d)) := by
    rw [lintegral_pos_iff_support hdm]
    have hsupp : Function.support (gibbsDensity V) = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  exact hpos.ne'

/-- The partition function is finite. -/
lemma partition_ne_top (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) : partition V ≠ ∞ := by
  have hq := quad_growth hV heven hH
  have hmaj : Integrable (fun x : Point d =>
      Real.exp (-V 0) * Real.exp (-(1 / 4) * ‖x‖ ^ 2)) volume :=
    integrable_gauss_quarter.const_mul _
  have h1 : partition V ≤ ∫⁻ x : Point d,
      ENNReal.ofReal (Real.exp (-V 0) * Real.exp (-(1 / 4) * ‖x‖ ^ 2)) := by
    unfold partition gibbsDensity
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := hq x
    have h3 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    linarith
  have h2 := ofReal_integral_eq_lintegral_ofReal hmaj
    (Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [← h2] at h1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1

/-- The Gibbs measure is a probability measure. -/
lemma isProbabilityMeasure_gibbs (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) : IsProbabilityMeasure (gibbs V) := by
  constructor
  have hZ : ∫⁻ x, gibbsDensity V x = partition V := rfl
  unfold gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul, hZ]
  exact ENNReal.inv_mul_cancel (partition_ne_zero hV.continuous) (partition_ne_top hV heven hH)

/-- The Gibbs measure of an even `C²` potential with `Hess V >= I` has mean zero. -/
theorem meanZero_gibbs (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) : MeanZero (gibbs V) := by
  have hVc : Continuous V := hV.continuous
  have hdm : Measurable (gibbsDensity V) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hVc.measurable.neg)
  have hdlt : ∀ᵐ x ∂(volume : Measure (Point d)), gibbsDensity V x < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have htoReal : ∀ x, (gibbsDensity V x).toReal = Real.exp (-V x) := fun x =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hF := integrable_exp_neg_smul hV heven hH
  have hInt' : Integrable (fun x : Point d => x) (volume.withDensity (gibbsDensity V)) := by
    rw [integrable_withDensity_iff_integrable_smul' hdm hdlt]
    simp_rw [htoReal]
    exact hF
  have hpart := partition_ne_zero (V := V) hVc
  have hc : (partition V)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpart
  refine ⟨hInt'.smul_measure hc, ?_⟩
  have hodd : ∫ x : Point d, Real.exp (-V x) • x = 0 := by
    have h1 := integral_neg_eq_self (fun x : Point d => Real.exp (-V x) • x) volume
    have h2 : (fun x : Point d => Real.exp (-V (-x)) • (-x)) =
        fun x => -(Real.exp (-V x) • x) := by
      funext x
      rw [heven, smul_neg]
    rw [h2, integral_neg] at h1
    have h3 : (2 : ℝ) • ∫ x : Point d, Real.exp (-V x) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  show ∫ x, x ∂((partition V)⁻¹ • volume.withDensity (gibbsDensity V)) = 0
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hdm hdlt]
  simp_rw [htoReal]
  rw [hodd, smul_zero]

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Warm.Init ====================

section

/-!
# The warm initialization for an even target with `I <= Hess V <= 2 I`

Zhou, Suzuki, arXiv:2611.05813, Lemma 7.1 (p. 57), proof in §7.2 (pp. 59–61), for a general even
potential `V ∈ C^∞(ℝ^d)` with `I <= Hess V <= 2 I` and a unit vector `u`: with
`f = 1/100 + (99/100) ϑ`, `Z = ∫ f(⟨u, x⟩) dπ_V` and `ν ~ f(⟨u, x⟩) π_V`,

* `1 − 1/√π ≤ Z ≤ 1` (`ZU_ge`, `ZU_le_one`);
* `ν` is a probability measure with `dν/dπ_V ≤ 3` and `dπ_V/dν ≤ 100` (`ratioBounds_nuU`);
* `ν(|⟨u, x⟩| ≤ 9/20) ≤ 3/100` (`nuU_slab_le`);
* `ν` has a smooth, positive, even density and mean zero (`hasSmoothPosEvenDensity_nuU`,
  `meanZero_nuU`).
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC SampQueryLB.Dev.Prop42 OAI.LogConcaveSampling

/-! ## The profile -/

section Profile

variable {ϑ : ℝ → ℝ}

lemma fInit_bounds (hϑ : IsSlabProfile ϑ) (t : ℝ) : 1 / 100 ≤ fInit ϑ t ∧ fInit ϑ t ≤ 1 := by
  have hb := hϑ.2.2.1 t
  unfold fInit
  constructor <;> linarith [hb.1, hb.2]

lemma fInit_of_ge (hϑ : IsSlabProfile ϑ) {t : ℝ} (ht : 1 / 2 ≤ |t|) : fInit ϑ t = 1 := by
  unfold fInit
  rw [hϑ.2.2.2.2 t ht]
  norm_num

lemma fInit_of_le (hϑ : IsSlabProfile ϑ) {t : ℝ} (ht : |t| ≤ 9 / 20) : fInit ϑ t = 1 / 100 := by
  unfold fInit
  rw [hϑ.2.2.2.1 t ht]
  norm_num

lemma fInit_neg (hϑ : IsSlabProfile ϑ) (t : ℝ) : fInit ϑ (-t) = fInit ϑ t := by
  unfold fInit
  rw [hϑ.2.1 t]

lemma contDiff_fInit (hϑ : IsSlabProfile ϑ) : ContDiff ℝ ∞ (fInit ϑ) := by
  unfold fInit
  exact contDiff_const.add (contDiff_const.mul hϑ.1)

end Profile

/-- `1/3 ≤ 1 − 1/√π`. -/
lemma one_third_le : (1 / 3 : ℝ) ≤ 1 - 1 / Real.sqrt Real.pi := by
  have h1 : (3 / 2 : ℝ) ≤ Real.sqrt Real.pi :=
    (Real.le_sqrt' (by norm_num)).2 (by nlinarith [Real.pi_gt_three])
  have h2 : 1 / Real.sqrt Real.pi ≤ 1 / (3 / 2) := one_div_le_one_div_of_le (by norm_num) h1
  norm_num at h2 ⊢
  linarith

variable {d : ℕ} {V : Point d → ℝ} {ϑ : ℝ → ℝ} {u : Point d}

/-- The density factor `f(⟨u, x⟩)`. -/
noncomputable def gU (ϑ : ℝ → ℝ) (u : Point d) (x : Point d) : ℝ≥0∞ :=
  ENNReal.ofReal (fInit ϑ ⟪u, x⟫)

/-- The normalizer `∫ f(⟨u, x⟩) dπ_V`. -/
noncomputable def ZU (V : Point d → ℝ) (ϑ : ℝ → ℝ) (u : Point d) : ℝ≥0∞ :=
  ∫⁻ x, gU ϑ u x ∂gibbs V

/-- The initialization `ν ~ f(⟨u, x⟩) π_V`. -/
noncomputable def nuU (V : Point d → ℝ) (ϑ : ℝ → ℝ) (u : Point d) : Measure (Point d) :=
  (ZU V ϑ u)⁻¹ • (gibbs V).withDensity (gU ϑ u)

lemma continuous_fU (hϑ : IsSlabProfile ϑ) (u : Point d) :
    Continuous fun x : Point d => fInit ϑ ⟪u, x⟫ :=
  (contDiff_fInit hϑ).continuous.comp (continuous_const.inner continuous_id)

lemma measurable_gU (hϑ : IsSlabProfile ϑ) (u : Point d) : Measurable (gU ϑ u) :=
  (continuous_fU hϑ u).measurable.ennreal_ofReal

lemma gU_le_one (hϑ : IsSlabProfile ϑ) (u x : Point d) : gU ϑ u x ≤ 1 := by
  unfold gU
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (fInit_bounds hϑ _).2

lemma gU_ge (hϑ : IsSlabProfile ϑ) (u x : Point d) : ENNReal.ofReal (1 / 100) ≤ gU ϑ u x :=
  ENNReal.ofReal_le_ofReal (fInit_bounds hϑ _).1

lemma gU_ne_zero (hϑ : IsSlabProfile ϑ) (u x : Point d) : gU ϑ u x ≠ 0 :=
  (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) (gU_ge hϑ u x)).ne'

lemma gU_ne_top (u x : Point d) : gU ϑ u x ≠ ⊤ := ENNReal.ofReal_ne_top

/-! ## The normalizer -/

lemma ZU_le_one (hϑ : IsSlabProfile ϑ) (hprob : IsProbabilityMeasure (gibbs V)) (u : Point d) :
    ZU V ϑ u ≤ 1 := by
  unfold ZU
  calc ∫⁻ x, gU ϑ u x ∂gibbs V ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂gibbs V :=
        lintegral_mono fun x => gU_le_one hϑ u x
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

/-- `Z ≥ 1 − 1/√π`. -/
theorem ZU_ge (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) (hH : HessianBetween V 1 2)
    (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ) (hu : ‖u‖ = 1) :
    ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ ZU V ϑ u := by
  have hS := measurableSet_oslab u (1 / 2)
  have h1 := gibbs_oslab_half_le hV heven hH hu
  have h2 := prob_compl_eq_one_sub (μ := gibbs V) hS
  have h3 : ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ gibbs V (oslab u (1 / 2))ᶜ := by
    rw [h2, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left h1 1
  refine h3.trans ?_
  unfold ZU
  rw [← lintegral_indicator_one hS.compl]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ (oslab u (1 / 2))ᶜ
  · rw [Set.indicator_of_mem hx]
    have hx' : 1 / 2 ≤ |⟪u, x⟫| := not_lt.1 hx
    show (1 : ℝ≥0∞) ≤ gU ϑ u x
    unfold gU
    rw [fInit_of_ge hϑ hx', ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

lemma ZU_ne_zero (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) (hH : HessianBetween V 1 2)
    (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ) (hu : ‖u‖ = 1) :
    ZU V ϑ u ≠ 0 :=
  (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by linarith [one_third_le]))
    (ZU_ge hV heven hH hprob hϑ hu)).ne'

lemma ZU_ne_top (hϑ : IsSlabProfile ϑ) (hprob : IsProbabilityMeasure (gibbs V)) (u : Point d) :
    ZU V ϑ u ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ZU_le_one hϑ hprob u)

lemma ZU_inv_le (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) (hH : HessianBetween V 1 2)
    (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ) (hu : ‖u‖ = 1) :
    (ZU V ϑ u)⁻¹ ≤ ENNReal.ofReal 3 := by
  have h1 : ENNReal.ofReal (1 / 3) ≤ ZU V ϑ u :=
    (ENNReal.ofReal_le_ofReal one_third_le).trans (ZU_ge hV heven hH hprob hϑ hu)
  have h2 := ENNReal.inv_le_inv.2 h1
  have e : ((1 : ℝ) / 3)⁻¹ = 3 := by norm_num
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num), e] at h2
  exact h2

/-! ## The initialization -/

theorem isProbabilityMeasure_nuU (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ)
    (hu : ‖u‖ = 1) : IsProbabilityMeasure (nuU V ϑ u) := by
  constructor
  have hZ : ∫⁻ x, gU ϑ u x ∂gibbs V = ZU V ϑ u := rfl
  unfold nuU
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul, hZ]
  exact ENNReal.inv_mul_cancel (ZU_ne_zero hV heven hH hprob hϑ hu) (ZU_ne_top hϑ hprob u)

/-- `ν(|⟨u, x⟩| ≤ 9/20) ≤ 3/100`. -/
theorem nuU_slab_le (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x) (hH : HessianBetween V 1 2)
    (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ) (hu : ‖u‖ = 1) :
    nuU V ϑ u {x | |⟪u, x⟫| ≤ 9 / 20} ≤ ENNReal.ofReal (3 / 100) := by
  have hS : MeasurableSet {x : Point d | |⟪u, x⟫| ≤ 9 / 20} :=
    (isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id))
      continuous_const).measurableSet
  have h1 : ∫⁻ x in {x : Point d | |⟪u, x⟫| ≤ 9 / 20}, gU ϑ u x ∂gibbs V ≤
      ENNReal.ofReal (1 / 100) := by
    calc ∫⁻ x in {x : Point d | |⟪u, x⟫| ≤ 9 / 20}, gU ϑ u x ∂gibbs V
        ≤ ∫⁻ _x in {x : Point d | |⟪u, x⟫| ≤ 9 / 20}, ENNReal.ofReal (1 / 100) ∂gibbs V :=
          setLIntegral_mono' hS fun x hx => by
            unfold gU
            rw [fInit_of_le hϑ hx]
      _ = ENNReal.ofReal (1 / 100) * gibbs V {x : Point d | |⟪u, x⟫| ≤ 9 / 20} :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1 / 100) * 1 := mul_le_mul' le_rfl prob_le_one
      _ = ENNReal.ofReal (1 / 100) := mul_one _
  unfold nuU
  rw [Measure.smul_apply, withDensity_apply _ hS, smul_eq_mul]
  calc (ZU V ϑ u)⁻¹ * ∫⁻ x in {x : Point d | |⟪u, x⟫| ≤ 9 / 20}, gU ϑ u x ∂gibbs V
      ≤ ENNReal.ofReal 3 * ENNReal.ofReal (1 / 100) :=
        mul_le_mul' (ZU_inv_le hV heven hH hprob hϑ hu) h1
    _ = ENNReal.ofReal (3 / 100) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- `dν/dπ ≤ 3` and `dπ/dν ≤ 100`. -/
theorem ratioBounds_nuU (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ)
    (hu : ‖u‖ = 1) : RatioBounds (nuU V ϑ u) (gibbs V) 3 100 := by
  have hprobν := isProbabilityMeasure_nuU hV heven hH hprob hϑ hu
  have hZ0 := ZU_ne_zero hV heven hH hprob hϑ hu
  have hZt := ZU_ne_top (V := V) hϑ hprob u
  have hZle := ZU_le_one (V := V) hϑ hprob u
  have hZinv := ZU_inv_le hV heven hH hprob hϑ hu
  obtain ⟨hd, hhd⟩ : ∃ hd : Point d → ℝ≥0∞, hd = (ZU V ϑ u)⁻¹ • gU ϑ u := ⟨_, rfl⟩
  have hhdm : Measurable hd := by
    rw [hhd]
    exact (measurable_gU hϑ u).const_smul _
  have hhdx : ∀ x, hd x = (ZU V ϑ u)⁻¹ * gU ϑ u x := fun x => by
    rw [hhd]
    rfl
  obtain ⟨π, hπ⟩ : ∃ π : Measure (Point d), π = gibbs V := ⟨_, rfl⟩
  have hprobπ : IsProbabilityMeasure π := by
    rw [hπ]
    exact hprob
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (Point d), ν = π.withDensity hd := ⟨_, rfl⟩
  have hνeq : nuU V ϑ u = ν := by
    rw [hν, hhd, hπ, withDensity_smul _ (measurable_gU hϑ u)]
    rfl
  have hprobν' : IsProbabilityMeasure ν := by
    rw [← hνeq]
    exact hprobν
  have hne0 : ∀ x, hd x ≠ 0 := fun x => by
    rw [hhdx]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 hZt) (gU_ne_zero hϑ u x)
  have hnet : ∀ x, hd x ≠ ⊤ := fun x => by
    rw [hhdx]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hZ0) (gU_ne_top u x)
  have hπν : π = ν.withDensity fun x => (hd x)⁻¹ := by
    rw [hν]
    exact (withDensity_inv_same hhdm (Filter.Eventually.of_forall hne0)
      (Filter.Eventually.of_forall hnet)).symm
  have hinvm : Measurable fun x => (hd x)⁻¹ := hhdm.inv
  rw [hνeq, ← hπ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hν]
    exact withDensity_absolutelyContinuous π hd
  · have h := Measure.rnDeriv_withDensity π hhdm
    rw [← hν] at h
    filter_upwards [h] with x hx
    rw [hx, hhdx]
    calc (ZU V ϑ u)⁻¹ * gU ϑ u x ≤ ENNReal.ofReal 3 * 1 :=
          mul_le_mul' hZinv (gU_le_one hϑ u x)
      _ = ENNReal.ofReal 3 := mul_one _
  · have h := withDensity_absolutelyContinuous ν fun x => (hd x)⁻¹
    rw [← hπν] at h
    exact h
  · have h := Measure.rnDeriv_withDensity ν hinvm
    rw [← hπν] at h
    filter_upwards [h] with x hx
    rw [hx, hhdx, ENNReal.mul_inv (Or.inr (gU_ne_top u x)) (Or.inr (gU_ne_zero hϑ u x)),
      inv_inv]
    have h1 : (gU ϑ u x)⁻¹ ≤ ENNReal.ofReal 100 := by
      have h2 := ENNReal.inv_le_inv.2 (gU_ge hϑ u x)
      have e : ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num), e] at h2
      exact h2
    calc ZU V ϑ u * (gU ϑ u x)⁻¹ ≤ 1 * ENNReal.ofReal 100 := mul_le_mul' hZle h1
      _ = ENNReal.ofReal 100 := one_mul _

/-! ## The density -/

/-- The density of `ν` with respect to Lebesgue measure. -/
noncomputable def rhoU (V : Point d → ℝ) (ϑ : ℝ → ℝ) (u : Point d) (x : Point d) : ℝ :=
  ((ZU V ϑ u).toReal)⁻¹ * ((partition V).toReal)⁻¹ * (Real.exp (-V x) * fInit ϑ ⟪u, x⟫)

theorem nuU_eq_withDensity (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ)
    (hu : ‖u‖ = 1) :
    nuU V ϑ u = volume.withDensity fun x => ENNReal.ofReal (rhoU V ϑ u x) := by
  have hZ0 := ZU_ne_zero hV heven hH hprob hϑ hu
  have hZt := ZU_ne_top (V := V) hϑ hprob u
  have hP0 := partition_ne_zero (V := V) hV.continuous
  have hPt := partition_ne_top hV heven hH
  have hdm := measurable_gibbsDensity hV.continuous
  have hgm := measurable_gU hϑ u
  have hZr : 0 < (ZU V ϑ u).toReal := ENNReal.toReal_pos hZ0 hZt
  have hPr : 0 < (partition V).toReal := ENNReal.toReal_pos hP0 hPt
  have e1 : (ZU V ϑ u)⁻¹ = ENNReal.ofReal ((ZU V ϑ u).toReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hZr, ENNReal.ofReal_toReal hZt]
  have e2 : (partition V)⁻¹ = ENNReal.ofReal ((partition V).toReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hPr, ENNReal.ofReal_toReal hPt]
  have hfun : (fun x => ENNReal.ofReal (rhoU V ϑ u x)) =
      ((ZU V ϑ u)⁻¹ * (partition V)⁻¹) • (gibbsDensity V * gU ϑ u) := by
    funext x
    have hf0 := (fInit_bounds hϑ ⟪u, x⟫).1
    show ENNReal.ofReal (rhoU V ϑ u x) =
      (ZU V ϑ u)⁻¹ * (partition V)⁻¹ * (gibbsDensity V x * gU ϑ u x)
    unfold rhoU gibbsDensity gU
    rw [e1, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hfun, withDensity_smul _ (hdm.mul hgm), withDensity_mul _ hdm hgm, ← smul_smul]
  unfold nuU gibbs
  rw [withDensity_smul_measure]

theorem hasSmoothPosEvenDensity_nuU (hV : ContDiff ℝ ∞ V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ)
    (hu : ‖u‖ = 1) : HasSmoothPosEvenDensity (nuU V ϑ u) := by
  have hV2 : ContDiff ℝ 2 V := contDiff_two_of_infty hV
  have hZ0 := ZU_ne_zero hV2 heven hH hprob hϑ hu
  have hZt := ZU_ne_top (V := V) hϑ hprob u
  have hP0 := partition_ne_zero (V := V) hV.continuous
  have hPt := partition_ne_top hV2 heven hH
  have hZr : 0 < (ZU V ϑ u).toReal := ENNReal.toReal_pos hZ0 hZt
  have hPr : 0 < (partition V).toReal := ENNReal.toReal_pos hP0 hPt
  refine ⟨rhoU V ϑ u, ?_, fun x => ?_, fun x => ?_, nuU_eq_withDensity hV2 heven hH hprob hϑ hu⟩
  · unfold rhoU
    have h1 : ContDiff ℝ ∞ fun x : Point d => Real.exp (-V x) := Real.contDiff_exp.comp hV.neg
    have h2 : ContDiff ℝ ∞ fun x : Point d => fInit ϑ ⟪u, x⟫ :=
      (contDiff_fInit hϑ).comp (contDiff_const.inner ℝ contDiff_id)
    exact contDiff_const.mul (h1.mul h2)
  · unfold rhoU
    have hf0 := (fInit_bounds hϑ ⟪u, x⟫).1
    have hf : 0 < fInit ϑ ⟪u, x⟫ := by linarith
    have he := Real.exp_pos (-V x)
    positivity
  · unfold rhoU
    rw [heven, inner_neg_right, fInit_neg hϑ]

/-- `ν` has mean zero. -/
theorem meanZero_nuU (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (hprob : IsProbabilityMeasure (gibbs V)) (hϑ : IsSlabProfile ϑ)
    (hu : ‖u‖ = 1) : MeanZero (nuU V ϑ u) := by
  have hZ0 := ZU_ne_zero hV heven hH hprob hϑ hu
  have hZt := ZU_ne_top (V := V) hϑ hprob u
  have hP0 := partition_ne_zero (V := V) hV.continuous
  have hPt := partition_ne_top hV heven hH
  have hZr : 0 < (ZU V ϑ u).toReal := ENNReal.toReal_pos hZ0 hZt
  have hPr : 0 < (partition V).toReal := ENNReal.toReal_pos hP0 hPt
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((ZU V ϑ u).toReal)⁻¹ * ((partition V).toReal)⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  have hρ : ∀ x, rhoU V ϑ u x = a * (Real.exp (-V x) * fInit ϑ ⟪u, x⟫) := fun x => by
    rw [ha]
    rfl
  have hρ0 : ∀ x, 0 ≤ rhoU V ϑ u x := fun x => by
    rw [hρ]
    have hf0 := (fInit_bounds hϑ ⟪u, x⟫).1
    have hf : 0 ≤ fInit ϑ ⟪u, x⟫ := by linarith
    have he := Real.exp_pos (-V x)
    positivity
  have hρc : Continuous (rhoU V ϑ u) := by
    have h : rhoU V ϑ u = fun x => a * (Real.exp (-V x) * fInit ϑ ⟪u, x⟫) := funext hρ
    rw [h]
    exact continuous_const.mul ((Real.continuous_exp.comp hV.continuous.neg).mul (continuous_fU hϑ u))
  have hdm : Measurable fun x => ENNReal.ofReal (rhoU V ϑ u x) := hρc.measurable.ennreal_ofReal
  have hdlt : ∀ᵐ x ∂(volume : Measure (Point d)), ENNReal.ofReal (rhoU V ϑ u x) < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have htoReal : ∀ x, (ENNReal.ofReal (rhoU V ϑ u x)).toReal = rhoU V ϑ u x := fun x =>
    ENNReal.toReal_ofReal (hρ0 x)
  have hF := integrable_exp_neg_smul hV heven hH
  have hInt : Integrable (fun x : Point d => rhoU V ϑ u x • x) volume := by
    have hmaj : Integrable (fun x : Point d => a * ‖Real.exp (-V x) • x‖) volume :=
      hF.norm.const_mul a
    refine hmaj.mono' (hρc.smul continuous_id).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hf := fInit_bounds hϑ ⟪u, x⟫
    have hf0 : 0 ≤ fInit ϑ ⟪u, x⟫ := by linarith [hf.1]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 x),
      abs_of_pos (Real.exp_pos _), hρ]
    have h1 : Real.exp (-V x) * fInit ϑ ⟪u, x⟫ ≤ Real.exp (-V x) * 1 :=
      mul_le_mul_of_nonneg_left hf.2 (Real.exp_pos _).le
    have h2 : a * (Real.exp (-V x) * fInit ϑ ⟪u, x⟫) * ‖x‖ ≤ a * (Real.exp (-V x) * 1) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha0.le) (norm_nonneg _)
    calc a * (Real.exp (-V x) * fInit ϑ ⟪u, x⟫) * ‖x‖ ≤ a * (Real.exp (-V x) * 1) * ‖x‖ := h2
      _ = a * (Real.exp (-V x) * ‖x‖) := by ring
  rw [nuU_eq_withDensity hV heven hH hprob hϑ hu]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hdm hdlt]
    simp_rw [htoReal]
    exact hInt
  · have hodd : ∫ x : Point d, rhoU V ϑ u x • x = 0 := by
      have h1 := integral_neg_eq_self (fun x : Point d => rhoU V ϑ u x • x) volume
      have hev : ∀ x, rhoU V ϑ u (-x) = rhoU V ϑ u x := fun x => by
        rw [hρ, hρ, heven, inner_neg_right, fInit_neg hϑ]
      have h2 : (fun x : Point d => rhoU V ϑ u (-x) • (-x)) =
          fun x => -(rhoU V ϑ u x • x) := by
        funext x
        rw [hev, smul_neg]
      rw [h2, integral_neg] at h1
      have h3 : (2 : ℝ) • ∫ x : Point d, rhoU V ϑ u x • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    rw [integral_withDensity_eq_integral_toReal_smul hdm hdlt]
    simp_rw [htoReal]
    exact hodd

end SampQueryLB.Dev.Warm

end

-- ==================== P2M.SampQueryLB.Tensor.Telescope ====================

section

/-!
# A telescoping estimate for products of orthogonal projections

Used for the angle between two tensor subspaces (Zhou, Suzuki, arXiv:2611.05813, Appendix A,
Lemmas A.1 and A.2). Let `R_1, …, R_m` be orthogonal projections of a real inner product space, not
necessarily commuting, and `Π = (1 − R_1) ⋯ (1 − R_m)`. Then for all `X`, `Y`

`(⟨X, Y⟩ − ⟨X, Π Y⟩)² ≤ (Σ_g ‖R_g X‖²) (‖Y‖² − ‖Π Y‖²)`,

because `Y − Π Y = Σ_g R_g Π_{>g} Y` and `Σ_g ‖R_g Π_{>g} Y‖² = ‖Y‖² − ‖Π Y‖²` by Pythagoras for each
projection. In particular `⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²` when `Π Y = 0` (`telescope_zero`), which
replaces the simultaneous diagonalization of commuting projections in Lemma A.2. Applied twice
(`two_level`) it also replaces the dual tensor of Lemma A.1.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthogonal projection, as an endomorphism: idempotent and symmetric. -/
structure IsProj (R : Module.End ℝ H) : Prop where
  idem : ∀ x, R (R x) = R x
  symm : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫

lemma IsProj.inner_self {R : Module.End ℝ H} (hR : IsProj R) (x y : H) :
    ⟪R x, R y⟫ = ⟪x, R y⟫ := by
  rw [hR.symm, hR.idem]

lemma IsProj.norm_sq {R : Module.End ℝ H} (hR : IsProj R) (y : H) :
    ‖y‖ ^ 2 = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by
  have h0 : ⟪R y, y - R y⟫ = 0 := by
    rw [inner_sub_right, hR.inner_self y y, hR.symm y y, sub_self]
  have h1 : y = R y + (y - R y) := by abel
  calc ‖y‖ ^ 2 = ‖R y + (y - R y)‖ ^ 2 := by rw [← h1]
    _ = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by rw [norm_add_sq_real, h0]; ring

lemma IsProj.norm_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

lemma IsProj.norm_sub_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖y - R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖y - R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- `(1 − R_1) ⋯ (1 − R_m)`. -/
def killOp (Rs : List (Module.End ℝ H)) : Module.End ℝ H := (Rs.map fun R => 1 - R).prod

lemma killOp_nil : killOp ([] : List (Module.End ℝ H)) = 1 := rfl

lemma killOp_cons (R : Module.End ℝ H) (Rs : List (Module.End ℝ H)) (y : H) :
    killOp (R :: Rs) y = killOp Rs y - R (killOp Rs y) := by
  simp [killOp, List.map_cons, List.prod_cons]

lemma add_sq_le_of_sq_le {d e p q u v : ℝ} (hd : d ^ 2 ≤ q * v) (he : e ^ 2 ≤ p * u)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (d + e) ^ 2 ≤ (p + q) * (u + v) := by
  have h1 : (d * e) ^ 2 ≤ ((p * v + q * u) / 2) ^ 2 := by
    have h2 : d ^ 2 * e ^ 2 ≤ q * v * (p * u) :=
      mul_le_mul hd he (sq_nonneg e) (mul_nonneg hq hv)
    nlinarith [sq_nonneg (p * v - q * u)]
  have h3 : |d * e| ≤ (p * v + q * u) / 2 :=
    abs_le_of_sq_le_sq h1 (by positivity)
  have h4 := (abs_le.1 h3).2
  nlinarith

/-- **The telescoping estimate.** -/
theorem telescope (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H) :
    (⟪X, Y⟫ - ⟪X, killOp Rs Y⟫) ^ 2 ≤
        (Rs.map fun R => ‖R X‖ ^ 2).sum * (‖Y‖ ^ 2 - ‖killOp Rs Y‖ ^ 2) ∧
      ‖killOp Rs Y‖ ≤ ‖Y‖ := by
  induction Rs with
  | nil => simp [killOp_nil]
  | cons R Rs ih =>
    have hR : IsProj R := hRs R List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun R' hR' => hRs R' (List.mem_cons_of_mem _ hR')
    obtain ⟨Y', hY'⟩ : ∃ Y' : H, Y' = killOp Rs Y := ⟨_, rfl⟩
    rw [← hY'] at ih1 ih2
    rw [killOp_cons, ← hY']
    have hpy := hR.norm_sq Y'
    have hS : 0 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨R', _, rfl⟩ := List.mem_map.1 hx
        positivity
    have hv : 0 ≤ ‖Y‖ ^ 2 - ‖Y'‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg Y') ih2 2
      linarith
    have he : ⟪X, R Y'⟫ ^ 2 ≤ ‖R X‖ ^ 2 * ‖R Y'‖ ^ 2 := by
      rw [← hR.inner_self X Y', ← mul_pow]
      have h1 := abs_le.1 (abs_real_inner_le_norm (R X) (R Y'))
      exact sq_le_sq' h1.1 h1.2
    constructor
    · have e1 : ⟪X, Y⟫ - ⟪X, Y' - R Y'⟫ = (⟪X, Y⟫ - ⟪X, Y'⟫) + ⟪X, R Y'⟫ := by
        rw [inner_sub_right]; ring
      have e2 : ‖Y‖ ^ 2 - ‖Y' - R Y'‖ ^ 2 = ‖R Y'‖ ^ 2 + (‖Y‖ ^ 2 - ‖Y'‖ ^ 2) := by
        rw [hpy]; ring
      rw [e1, e2, List.map_cons, List.sum_cons]
      exact add_sq_le_of_sq_le ih1 he (sq_nonneg _) hS (sq_nonneg _) hv
    · exact (hR.norm_sub_le Y').trans ih2

/-- If the product of the complements annihilates `Y`, then
`⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²`. -/
theorem telescope_zero (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H)
    (hY : killOp Rs Y = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum * ‖Y‖ ^ 2 := by
  have h := (telescope Rs hRs X Y).1
  rw [hY, inner_zero_right, norm_zero] at h
  simpa using h

/-- **Two levels.** Each projection `R g` of a list comes with a second list `Ss g`. If `Y` is
annihilated by the complements of the `R g`, `X` by the complements of every `Ss g`, and
`‖S (R g) W‖ ≤ a ‖R g W‖` for `S` in `Ss g`, then `⟨X, Y⟩² ≤ N₂ N₁ a² ‖X‖² ‖Y‖²`, with `N₂`, `N₁`
bounds for the lengths of the lists. -/
theorem two_level {γ : Type*} (gs : List γ) (R : γ → Module.End ℝ H)
    (Ss : γ → List (Module.End ℝ H)) (hRs : ∀ g ∈ gs, IsProj (R g))
    (hSs : ∀ g ∈ gs, ∀ S ∈ Ss g, IsProj S) {a : ℝ}
    (hdecay : ∀ g ∈ gs, ∀ S ∈ Ss g, ∀ W : H, ‖S (R g W)‖ ≤ a * ‖R g W‖) {N₁ N₂ : ℕ}
    (hN₁ : ∀ g ∈ gs, (Ss g).length ≤ N₁) (hN₂ : gs.length ≤ N₂) (X Y : H)
    (hY : killOp (gs.map R) Y = 0) (hX : ∀ g ∈ gs, killOp (Ss g) X = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (N₂ : ℝ) * N₁ * a ^ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  have hone : ∀ g ∈ gs, ‖R g X‖ ^ 2 ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
    intro g hg
    have hRp := hRs g hg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖R g X‖ ^ 2 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have h1 := telescope_zero (Ss g) (hSs g hg) (R g X) X (hX g hg)
    have h2 : ⟪R g X, X⟫ = t := by
      rw [ht, hRp.symm X X, ← hRp.inner_self X X, real_inner_self_eq_norm_sq]
    have h3 : ((Ss g).map fun S => ‖S (R g X)‖ ^ 2).sum ≤ (N₁ : ℝ) * (a ^ 2 * t) := by
      have h4 : ∀ x ∈ (Ss g).map (fun S => ‖S (R g X)‖ ^ 2), x ≤ a ^ 2 * t := by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
        have h5 := hdecay g hg S hS X
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        rw [mul_pow, ← ht] at h6
        exact h6
      have h7 := List.sum_le_card_nsmul _ _ h4
      rw [List.length_map, nsmul_eq_mul] at h7
      have h8 : ((Ss g).length : ℝ) * (a ^ 2 * t) ≤ (N₁ : ℝ) * (a ^ 2 * t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN₁ g hg) (by positivity)
      exact h7.trans h8
    rw [h2] at h1
    have h9 : t ^ 2 ≤ (N₁ : ℝ) * (a ^ 2 * t) * ‖X‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    rw [← ht]
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; positivity
    · have h10 : t * t ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 * t := by nlinarith
      exact le_of_mul_le_mul_right h10 hpos
  have hproj : ∀ R' ∈ gs.map R, IsProj R' := by
    intro R' hR'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
    exact hRs g hg
  have h1 := telescope_zero (gs.map R) hproj X Y hY
  have h2 : ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum ≤
      (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) := by
    have h4 : ∀ x ∈ (gs.map R).map (fun R' => ‖R' X‖ ^ 2), x ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
      intro x hx
      obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
      exact hone g hg
    have h7 := List.sum_le_card_nsmul _ _ h4
    rw [List.length_map, List.length_map, nsmul_eq_mul] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN₂) (by positivity))
  calc ⟪X, Y⟫ ^ 2 ≤ ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum * ‖Y‖ ^ 2 := h1
    _ ≤ (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) * ‖Y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by ring

/-- If the projections of a list commute and the complements of two of them (at different
indices) already annihilate `Z`, then so does the product of all the complements. -/
lemma killOp_map_eq_zero {γ : Type*} [DecidableEq γ] (gs : List γ) (R : γ → Module.End ℝ H)
    (hcomm : ∀ g ∈ gs, ∀ g' ∈ gs, Commute (R g) (R g')) {g₁ g₂ : γ} (h₁ : g₁ ∈ gs)
    (h₂ : g₂ ∈ gs) (hne : g₁ ≠ g₂) (Z : H) (hZ : (1 - R g₁) ((1 - R g₂) Z) = 0) :
    killOp (gs.map R) Z = 0 := by
  have h₂' : g₂ ∈ gs.erase g₁ := (List.mem_erase_of_ne hne.symm).2 h₂
  have hperm : gs.Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) := by
    have p1 : gs.Perm (g₁ :: gs.erase g₁) := List.perm_cons_erase h₁
    have p2 : (gs.erase g₁).Perm (g₂ :: (gs.erase g₁).erase g₂) := List.perm_cons_erase h₂'
    have p3 : (g₁ :: gs.erase g₁).Perm (g₁ :: g₂ :: (gs.erase g₁).erase g₂) := p2.cons g₁
    have p4 : (g₁ :: g₂ :: (gs.erase g₁).erase g₂).Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) :=
      (List.perm_append_comm (l₁ := [g₁, g₂]) (l₂ := (gs.erase g₁).erase g₂))
    exact (p1.trans p3).trans p4
  have hpw : (gs.map fun g => 1 - R g).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun A hA B hB => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hA
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hB
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm g hg g' hg'))
  have hprod : killOp (gs.map R) =
      ((((gs.erase g₁).erase g₂) ++ [g₁, g₂]).map fun g => 1 - R g).prod := by
    unfold killOp
    rw [List.map_map]
    exact List.Perm.prod_eq' (hperm.map _) hpw
  rw [hprod, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Module.End.mul_apply, Module.End.mul_apply, hZ, map_zero]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Slots ====================

section

/-!
# Projections acting on the slots of a tensor

A tensor of order `M` over `ℝ^n` is a function of a multi-index `ι : M → Fin n`. For a slot `m` and
vectors `a`, `b`, `slotOp m a b` is the rank-one operator `a bᵀ` acting on slot `m`:

`(slotOp m a b T)(ι) = a(ι m) Σ_c b(c) T(ι[m ↦ c])`.

Everything follows from one change of variables, the involution `(ι, c) ↦ (ι[m ↦ c], ι m)`
(`sum_swap`): the adjoint of `slotOp m a b` is `slotOp m b a`; operators at the same slot compose
like rank-one matrices; operators at different slots commute; and a pure tensor `⊗ v_m` is mapped
to `⟨b, v_m⟩` times the pure tensor with `v_m` replaced by `a`. For a unit vector `w`,
`slotOp m w w` is the orthogonal projection onto `w` in slot `m`, and `slotProd l w` is the
projection onto `⊗_{m ∈ l} w_m` in the slots of a list `l` without repetition. These are the
projections `R_{b,ν}` of the proof of Lemma A.2 of Zhou, Suzuki, arXiv:2611.05813 (p. 91).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

/-- Tensors of order `M` over `ℝ^n`. -/
abbrev Ten (M : Type*) [Fintype M] [DecidableEq M] (n : ℕ) := EuclideanSpace ℝ (M → Fin n)

lemma inner_ten (T T' : Ten M n) : ⟪T, T'⟫ = ∑ ι, T ι * T' ι := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp [mul_comm]

/-- The change of variables `(ι, c) ↦ (ι[m ↦ c], ι m)`. -/
lemma sum_swap (m : M) (Ψ : (M → Fin n) → Fin n → ℝ) :
    ∑ ι, ∑ c, Ψ ι c = ∑ ι, ∑ c, Ψ (Function.update ι m c) (ι m) := by
  let e : (M → Fin n) × Fin n ≃ (M → Fin n) × Fin n :=
    { toFun := fun p => (Function.update p.1 m p.2, p.1 m)
      invFun := fun p => (Function.update p.1 m p.2, p.1 m)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp e (fun p => Ψ p.1 p.2)).symm

/-- The rank-one operator `a bᵀ` acting on slot `m`. -/
def slotOp (m : M) (a b : Fin n → ℝ) : Module.End ℝ (Ten M n) where
  toFun T := WithLp.toLp 2 fun ι => a (ι m) * ∑ c, b c * T (Function.update ι m c)
  map_add' T T' := by
    ext ι
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext ι
    simp [Finset.mul_sum, mul_left_comm]

lemma slotOp_apply (m : M) (a b : Fin n → ℝ) (T : Ten M n) (ι : M → Fin n) :
    slotOp m a b T ι = a (ι m) * ∑ c, b c * T (Function.update ι m c) := rfl

/-- The adjoint of `a bᵀ` is `b aᵀ`. -/
lemma slotOp_adjoint (m : M) (a b : Fin n → ℝ) (T T' : Ten M n) :
    ⟪slotOp m a b T, T'⟫ = ⟪T, slotOp m b a T'⟫ := by
  rw [inner_ten, inner_ten]
  have h1 : ∀ ι : M → Fin n, slotOp m a b T ι * T' ι =
      ∑ c, a (ι m) * b c * T (Function.update ι m c) * T' ι := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∀ ι : M → Fin n, T ι * slotOp m b a T' ι =
      ∑ c, a c * b (ι m) * T ι * T' (Function.update ι m c) := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [h1, h2]
  rw [sum_swap m]
  simp

/-- Two operators at the same slot compose like rank-one matrices. -/
lemma slotOp_comp_same (m : M) (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m a' b' T) = (∑ c, b c * a' c) • slotOp m a b' T := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply, slotOp_apply]
  have h : ∀ c : Fin n, b c * slotOp m a' b' T (Function.update ι m c) =
      b c * a' c * ∑ c', b' c' * T (Function.update ι m c') := by
    intro c
    rw [slotOp_apply]
    simp only [Function.update_self, Function.update_idem]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  ring

/-- Operators at different slots commute. -/
lemma slotOp_comm {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m' a' b' T) = slotOp m' a' b' (slotOp m a b T) := by
  ext ι
  rw [slotOp_apply, slotOp_apply]
  have h1 : ∀ c : Fin n, b c * slotOp m' a' b' T (Function.update ι m c) =
      ∑ c', a' (ι m') * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c
    rw [slotOp_apply, Function.update_of_ne hne.symm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have h2 : ∀ c' : Fin n, b' c' * slotOp m a b T (Function.update ι m' c') =
      ∑ c, a (ι m) * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c'
    rw [slotOp_apply, Function.update_of_ne hne, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Function.update_comm hne.symm]
    ring
  simp_rw [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by ring

lemma slotOp_commute {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) :
    Commute (slotOp (n := n) m a b) (slotOp m' a' b') :=
  LinearMap.ext fun T => slotOp_comm hne a b a' b' T

/-- `w` is a unit vector. -/
def IsUnitVec (w : Fin n → ℝ) : Prop := ∑ c, w c * w c = 1

/-- For a unit vector `w`, `w wᵀ` at slot `m` is an orthogonal projection. -/
lemma slotOp_isProj (m : M) {w : Fin n → ℝ} (hw : IsUnitVec w) :
    IsProj (slotOp (M := M) m w w) where
  idem T := by rw [slotOp_comp_same, hw, one_smul]
  symm T T' := slotOp_adjoint m w w T T'

lemma norm_sq_slotOp (m : M) (a : Fin n → ℝ) {b : Fin n → ℝ} (hb : IsUnitVec b) (Z : Ten M n) :
    ‖slotOp m a b Z‖ ^ 2 = (∑ c, a c * a c) * ‖slotOp m b b Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, slotOp_adjoint, slotOp_comp_same, real_inner_smul_right,
    ← (slotOp_isProj m hb).inner_self Z Z, real_inner_self_eq_norm_sq]

/-- For unit vectors, `‖P_a P_b Z‖ = |⟨a, b⟩| ‖P_b Z‖` at one slot. -/
lemma norm_slotOp_slotOp (m : M) {a b : Fin n → ℝ} (ha : IsUnitVec a) (hb : IsUnitVec b)
    (Z : Ten M n) :
    ‖slotOp m a a (slotOp m b b Z)‖ = |∑ c, a c * b c| * ‖slotOp m b b Z‖ := by
  rw [slotOp_comp_same, norm_smul, Real.norm_eq_abs]
  congr 1
  have h := norm_sq_slotOp m a hb Z
  rw [ha, one_mul] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-! ## Pure tensors -/

/-- The pure tensor `⊗_m v_m`. -/
def pureT (v : M → Fin n → ℝ) : Ten M n := WithLp.toLp 2 fun ι => ∏ m, v m (ι m)

lemma pureT_apply (v : M → Fin n → ℝ) (ι : M → Fin n) : pureT v ι = ∏ m, v m (ι m) := rfl

lemma slotOp_pureT (m : M) (a b : Fin n → ℝ) (v : M → Fin n → ℝ) :
    slotOp m a b (pureT v) = (∑ c, b c * v m c) • pureT (Function.update v m a) := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply]
  have h1 : ∀ c : Fin n, pureT v (Function.update ι m c) =
      v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    intro c
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  have h2 : pureT (Function.update v m a) ι =
      a (ι m) * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  simp_rw [h1]
  rw [h2]
  have h3 : ∀ c : Fin n, b c * (v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m')) =
      b c * v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := fun c => by ring
  simp_rw [h3]
  rw [← Finset.sum_mul]
  ring

lemma inner_pureT (v v' : M → Fin n → ℝ) :
    ⟪pureT v, pureT v'⟫ = ∏ m, ∑ c, v m c * v' m c := by
  rw [inner_ten, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [pureT_apply, pureT_apply, Finset.prod_mul_distrib]

lemma norm_pureT {v : M → Fin n → ℝ} (hv : ∀ m, IsUnitVec (v m)) : ‖pureT v‖ = 1 := by
  have h : ‖pureT v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_eq_one fun m _ => hv m
  have h0 : (0 : ℝ) ≤ ‖pureT v‖ := norm_nonneg _
  nlinarith

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Levels ====================

section

/-!
# The levels of the slots, and disjoint chunks of slots

Zhou, Suzuki, arXiv:2611.05813, §4.1: the tensor `ψ_j` has `S_j = Σ_{k ≤ h−j} K^k` slots, the first
one carrying the direction of block `j`, the next `K` that of block `j+1`, and so on. With
`sig K k = Σ_{l < k} K^l`, slot `r` has level `k` exactly when `sig K k ≤ r < sig K (k+1)`
(`slotLevel_sig_add`, `slotLevel_le`).

For `j < i`, `p ≥ 4` and `(t s) k' ≤ K`, the tensor `ψ_j^{⊗p}` contains `4 t s` pairwise disjoint
chunks of slots, each with `k' K^{l'}` slots of level `i + l'` for every `l' ≤ h − i`
(`chunkSlot`); this is the room used in the proof of Lemma 5.8 (p. 43), where the tensor contains
`ψ_i^{⊗N}` with `N = p K^{i−j} ≥ 4K`.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

/-- `sig K k = Σ_{l < k} K^l`: the first slot of level `k`. -/
def sig (K k : ℕ) : ℕ := ∑ l ∈ Finset.range k, K ^ l

lemma sig_succ (K k : ℕ) : sig K (k + 1) = sig K k + K ^ k := Finset.sum_range_succ _ _

lemma sig_mono (K : ℕ) {k k' : ℕ} (h : k ≤ k') : sig K k ≤ sig K k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma le_sig {K : ℕ} (hK : 1 ≤ K) (k : ℕ) : k ≤ sig K k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sig_succ]
    have : 1 ≤ K ^ k := Nat.one_le_pow _ _ hK
    omega

/-- Slot `sig K k + c` with `c < K^k` has level `k`. -/
lemma slotLevel_sig_add {K : ℕ} (hK : 1 ≤ K) (k c : ℕ) (hc : c < K ^ k) :
    slotLevel K (sig K k + c) = k := by
  unfold slotLevel
  have h : (Finset.range (sig K k + c + 1)).filter
      (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ sig K k + c) = Finset.range k := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      have h' : sig K (k' + 1) ≤ sig K k + c := h
      by_contra hk
      have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
      rw [sig_succ] at h1
      omega
    · intro hk
      refine ⟨?_, ?_⟩
      · have := le_sig hK k
        omega
      · have h1 : sig K (k' + 1) ≤ sig K k := sig_mono K (by omega)
        exact h1.trans (Nat.le_add_right _ _)
  rw [h, Finset.card_range]

/-- A slot before `sig K (k+1)` has level at most `k`. -/
lemma slotLevel_le {K : ℕ} (k r : ℕ) (hr : r < sig K (k + 1)) : slotLevel K r ≤ k := by
  unfold slotLevel
  have h : (Finset.range (r + 1)).filter (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ r) ⊆
      Finset.range k := by
    intro k' hk'
    rw [Finset.mem_filter] at hk'
    have h' : sig K (k' + 1) ≤ r := hk'.2
    rw [Finset.mem_range]
    by_contra hk
    have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
    omega
  calc _ ≤ (Finset.range k).card := Finset.card_le_card h
    _ = k := Finset.card_range k

lemma S_eq_sig (n : ℕ) (j : Lvl n) : S n j = sig (KK n) (hh n - j + 1) := rfl

lemma one_le_KK (n : ℕ) : 1 ≤ KK n := by
  unfold KK QQ
  exact Nat.one_le_pow _ _ (Nat.one_le_two_pow)

lemma S_pos (n : ℕ) (j : Lvl n) : 0 < S n j := by
  rw [S_eq_sig]
  have := le_sig (one_le_KK n) (hh n - j + 1)
  omega

lemma four_le_deg {n : ℕ} (p : Deg n) : 4 ≤ p.1 := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter] at h
  exact h.2.1

/-- The level of a slot of `ψ_j^{⊗p}`. -/
noncomputable def lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : ℕ :=
  (j : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j)

lemma lvl_le {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : lvl j p m ≤ hh n := by
  unfold lvl
  have h1 : (m : ℕ) % S n j < sig (KK n) (hh n - j + 1) := by
    rw [← S_eq_sig]
    exact Nat.mod_lt _ (S_pos n j)
  have h2 := slotLevel_le (hh n - j) _ h1
  have h3 : (j : ℕ) ≤ hh n := Nat.lt_succ_iff.1 j.2
  omega

lemma le_lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : (j : ℕ) ≤ lvl j p m :=
  Nat.le_add_right _ _

/-! ## Chunks -/

section Chunks

variable {n : ℕ} {i j : Lvl n} (hji : j < i) (p : Deg n) {ts k' : ℕ} (hk : ts * k' ≤ KK n)

/-- The index set of one chunk: for each `l' ≤ h − i`, `k' K^{l'}` positions. -/
abbrev ChunkIdx (n : ℕ) (i : Lvl n) (k' : ℕ) := Σ l' : Fin (hh n - i + 1), Fin (k' * KK n ^ (l' : ℕ))

/-- The position inside one copy of `ψ_j` of an element of chunk `q`. -/
noncomputable def chunkPos (n : ℕ) (i j : Lvl n) {k' : ℕ} (q : ℕ) (z : ChunkIdx n i k') : ℕ :=
  sig (KK n) ((i : ℕ) - j + z.1) + (q * (k' * KK n ^ (z.1 : ℕ)) + z.2)

include hji hk in
lemma chunkPos_lt_pow {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < KK n ^ ((i : ℕ) - j + z.1) := by
  have hK := one_le_KK n
  have hji' : (j : ℕ) < i := hji
  have h1 : (z.2 : ℕ) < k' * KK n ^ (z.1 : ℕ) := z.2.2
  have h2 : q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < ts * (k' * KK n ^ (z.1 : ℕ)) := by
    calc q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < q * (k' * KK n ^ (z.1 : ℕ)) + k' * KK n ^ (z.1 : ℕ) :=
          Nat.add_lt_add_left h1 _
      _ = (q + 1) * (k' * KK n ^ (z.1 : ℕ)) := by ring
      _ ≤ ts * (k' * KK n ^ (z.1 : ℕ)) := Nat.mul_le_mul_right _ hq
  have h3 : ts * (k' * KK n ^ (z.1 : ℕ)) ≤ KK n ^ ((i : ℕ) - j + z.1) := by
    calc ts * (k' * KK n ^ (z.1 : ℕ)) = ts * k' * KK n ^ (z.1 : ℕ) := by ring
      _ ≤ KK n * KK n ^ (z.1 : ℕ) := Nat.mul_le_mul_right _ hk
      _ ≤ KK n ^ ((i : ℕ) - j) * KK n ^ (z.1 : ℕ) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = KK n ^ ((i : ℕ) - j + z.1) := (pow_add _ _ _).symm
  omega

include hji hk in
lemma chunkPos_lt {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') : chunkPos n i j q z < S n j := by
  have h1 := chunkPos_lt_pow hji hk hq z
  have h2 : sig (KK n) ((i : ℕ) - j + z.1 + 1) ≤ sig (KK n) (hh n - j + 1) := by
    refine sig_mono _ ?_
    have h3 : (z.1 : ℕ) < hh n - i + 1 := z.1.2
    have h4 : (j : ℕ) < i := hji
    have h5 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
    omega
  rw [sig_succ] at h2
  rw [S_eq_sig]
  unfold chunkPos
  omega

include hji hk in
lemma slotLevel_chunkPos {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    slotLevel (KK n) (chunkPos n i j q z) = (i : ℕ) - j + z.1 :=
  slotLevel_sig_add (one_le_KK n) _ _ (chunkPos_lt_pow hji hk hq z)

/-- The slot of `ψ_j^{⊗p}` in copy `e < 4`, chunk `q`, at the index `z`. -/
noncomputable def chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') : Fin (p.1 * S n j) :=
  ⟨(e : ℕ) * S n j + chunkPos n i j q z, by
    have h1 := chunkPos_lt hji hk q.2 z
    have h2 : ((e : ℕ) + 1) * S n j ≤ p.1 * S n j :=
      Nat.mul_le_mul_right _ (by have := e.2; have := four_le_deg p; omega)
    have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
    omega⟩

lemma chunkSlot_mod (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) % S n j = chunkPos n i j q z := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) % S n j = _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (chunkPos_lt hji hk q.2 z)]

lemma chunkSlot_div (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) / S n j = e := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) / S n j = _
  have h1 := chunkPos_lt hji hk q.2 z
  refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
  have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
  omega

/-- The level of a chunk slot. -/
lemma lvl_chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    lvl j p (chunkSlot hji p hk e q z) = (i : ℕ) + z.1 := by
  unfold lvl
  rw [chunkSlot_mod, slotLevel_chunkPos hji hk q.2 z]
  have h4 : (j : ℕ) < i := hji
  omega

/-- Different copies, chunks or indices give different slots. -/
lemma chunkSlot_injective {e e' : Fin (2 * 2)} {q q' : Fin ts} {z z' : ChunkIdx n i k'}
    (h : chunkSlot hji p hk e q z = chunkSlot hji p hk e' q' z') : e = e' ∧ q = q' ∧ z = z' := by
  have hd : (e : ℕ) = e' := by rw [← chunkSlot_div hji p hk e q z, h, chunkSlot_div]
  have hm : chunkPos n i j q z = chunkPos n i j q' z' := by
    rw [← chunkSlot_mod hji p hk e q z, h, chunkSlot_mod]
  have hl : (z.1 : ℕ) = z'.1 := by
    have h1 := slotLevel_chunkPos hji hk q.2 z
    have h2 := slotLevel_chunkPos hji hk q'.2 z'
    rw [hm] at h1
    omega
  obtain ⟨l', c⟩ := z
  obtain ⟨l'', c'⟩ := z'
  have hl' : l' = l'' := Fin.ext hl
  subst hl'
  unfold chunkPos at hm
  have hw : 0 < k' * KK n ^ (l' : ℕ) := lt_of_le_of_lt (Nat.zero_le _) c.2
  have hqc : q.1 * (k' * KK n ^ (l' : ℕ)) + c = q'.1 * (k' * KK n ^ (l' : ℕ)) + c' := by
    simpa using hm
  have hq1 : (q.1 * (k' * KK n ^ (l' : ℕ)) + c) / (k' * KK n ^ (l' : ℕ)) = q.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c.2
    have h3 : (q.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hq2 : (q'.1 * (k' * KK n ^ (l' : ℕ)) + c') / (k' * KK n ^ (l' : ℕ)) = q'.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c'.2
    have h3 : (q'.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q'.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hqq : q.1 = q'.1 := by rw [← hq1, hqc, hq2]
  have hcc : (c : ℕ) = c' := by
    rw [hqq] at hqc
    omega
  exact ⟨Fin.ext hd, Fin.ext hqq, by rw [Fin.ext hcc]⟩

end Chunks

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Cutoff ====================

section

/-!
# The radial cutoff vanishes to second order at its zeros

Zhou, Suzuki, arXiv:2611.05813, footnote 2 (p. 24): `χ = 1` on `[0.7, 0.95]`, with support
`[0.65, 1]`. In the proof of Lemma 5.8 (p. 43) the source uses that the cutoff `C_j` is smooth and
nonnegative, so that its gradient vanishes at its zeros. Here the same conclusion is drawn from an
explicit bound: `χ(r) ≤ C (r − r₀)²` whenever `χ(r₀) = 0` (`chiCut_le_sq_of_zero`), which follows
from `e^{−1/t} ≤ 2t²`. No derivative of `χ` is needed.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

lemma bumpRho_nonneg (t : ℝ) : 0 ≤ bumpRho t := by
  unfold bumpRho
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma bumpRho_of_nonpos {t : ℝ} (h : t ≤ 0) : bumpRho t = 0 := by
  unfold bumpRho
  rw [if_neg (not_lt.2 h)]

lemma bumpRho_pos {t : ℝ} (h : 0 < t) : 0 < bumpRho t := by
  unfold bumpRho
  rw [if_pos h]
  exact Real.exp_pos _

lemma bumpRho_le_sq {t : ℝ} (h : 0 < t) : bumpRho t ≤ 2 * t ^ 2 := by
  unfold bumpRho
  rw [if_pos h]
  have hx : 0 < 1 / t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx.le
  have h2 : (1 / t) ^ 2 / 2 ≤ Real.exp (1 / t) := by nlinarith [sq_nonneg (1 / t)]
  have h3 : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [h3, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (2 * t ^ 2)⁻¹ = (1 / t) ^ 2 / 2 := by
        field_simp
    _ ≤ _ := h2

/-- One factor of `χ`: `G(a) = ϱ(a) / (ϱ(a) + ϱ(1/20 − a))`. -/
noncomputable def Gcut (a : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho (1 / 20 - a))

/-- The constant of the quadratic bound. -/
noncomputable def Cg : ℝ := 2 * Real.exp 40

lemma Cg_pos : 0 < Cg := by
  unfold Cg
  positivity

lemma Gcut_nonneg (a : ℝ) : 0 ≤ Gcut a :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_le_one (a : ℝ) : Gcut a ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg _))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_of_nonpos {a : ℝ} (h : a ≤ 0) : Gcut a = 0 := by
  unfold Gcut
  rw [bumpRho_of_nonpos h, zero_div]

lemma Gcut_pos {a : ℝ} (h : 0 < a) : 0 < Gcut a :=
  div_pos (bumpRho_pos h) (add_pos_of_pos_of_nonneg (bumpRho_pos h) (bumpRho_nonneg _))

lemma Gcut_le_sq {a : ℝ} (h : 0 ≤ a) : Gcut a ≤ Cg * a ^ 2 := by
  have he : (800 : ℝ) ≤ Real.exp 40 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)
    norm_num at this
    linarith
  rcases eq_or_lt_of_le h with h0 | hpos
  · rw [← h0, Gcut_of_nonpos le_rfl]
    simp
  by_cases hbig : (1 : ℝ) / 40 ≤ a
  · have h1 : (1 : ℝ) / 1600 ≤ a ^ 2 := by nlinarith
    have h2 : 1 ≤ Cg * a ^ 2 := by
      unfold Cg
      nlinarith [Real.exp_pos 40]
    exact (Gcut_le_one a).trans h2
  · have hb : (1 : ℝ) / 40 < 1 / 20 - a := by
      have := not_le.1 hbig
      linarith
    have hb0 : 0 < 1 / 20 - a := by linarith
    have hρb : Real.exp (-40) ≤ bumpRho (1 / 20 - a) := by
      unfold bumpRho
      rw [if_pos hb0]
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hb0]
      linarith
    have hden : 0 < bumpRho a + bumpRho (1 / 20 - a) :=
      add_pos_of_pos_of_nonneg (bumpRho_pos hpos) (bumpRho_nonneg _)
    unfold Gcut
    rw [div_le_iff₀ hden]
    have h1 := bumpRho_le_sq hpos
    have h2 : 1 ≤ Real.exp 40 * bumpRho (1 / 20 - a) := by
      have h3 : Real.exp 40 * Real.exp (-40) = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.exp 40 * Real.exp (-40) := h3.symm
        _ ≤ Real.exp 40 * bumpRho (1 / 20 - a) :=
            mul_le_mul_of_nonneg_left hρb (Real.exp_pos _).le
    have h4 : 0 ≤ a ^ 2 := sq_nonneg a
    have h5 : 0 ≤ Cg * a ^ 2 * bumpRho a :=
      mul_nonneg (mul_nonneg Cg_pos.le h4) (bumpRho_nonneg a)
    calc bumpRho a ≤ 2 * a ^ 2 := h1
      _ ≤ 2 * a ^ 2 * (Real.exp 40 * bumpRho (1 / 20 - a)) := le_mul_of_one_le_right (by positivity) h2
      _ = Cg * a ^ 2 * bumpRho (1 / 20 - a) := by unfold Cg; ring
      _ ≤ Cg * a ^ 2 * (bumpRho a + bumpRho (1 / 20 - a)) := by nlinarith

lemma chiCut_eq (r : ℝ) : chiCut r = Gcut (r - 0.65) * Gcut (1 - r) := by
  have e1 : (0.7 : ℝ) - r = 1 / 20 - (r - 0.65) := by norm_num; ring
  have e2 : r - (0.95 : ℝ) = 1 / 20 - (1 - r) := by norm_num; ring
  unfold chiCut Gcut
  rw [e1, e2]

lemma chiCut_nonneg (r : ℝ) : 0 ≤ chiCut r := by
  rw [chiCut_eq]
  exact mul_nonneg (Gcut_nonneg _) (Gcut_nonneg _)

lemma chiCut_le_one (r : ℝ) : chiCut r ≤ 1 := by
  rw [chiCut_eq]
  exact mul_le_one₀ (Gcut_le_one _) (Gcut_nonneg _) (Gcut_le_one _)

lemma chiCut_of_le {r : ℝ} (h : r ≤ 0.65) : chiCut r = 0 := by
  rw [chiCut_eq, Gcut_of_nonpos (by linarith), zero_mul]

/-- `χ(r) ≤ C (r − r₀)²` at a zero `r₀` of `χ`. -/
lemma chiCut_le_sq_of_zero {r₀ r : ℝ} (h0 : chiCut r₀ = 0) : chiCut r ≤ Cg * (r - r₀) ^ 2 := by
  rw [chiCut_eq] at h0
  have hCg := Cg_pos
  rcases mul_eq_zero.1 h0 with h | h
  · have hr0 : r₀ ≤ 0.65 := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < r₀ - 0.65)).ne' h
    have h1 : chiCut r ≤ Gcut (r - 0.65) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_right (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : r - 0.65 ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ r - 0.65 := (not_le.1 hr).le
      have h2 : (r - 0.65) ^ 2 ≤ (r - r₀) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))
  · have hr0 : 1 ≤ r₀ := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < 1 - r₀)).ne' h
    have h1 : chiCut r ≤ Gcut (1 - r) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_left (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : 1 - r ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ 1 - r := (not_le.1 hr).le
      have h2 : (1 - r) ^ 2 ≤ (r - r₀) ^ 2 := by
        have h3 : (1 - r) ^ 2 ≤ (r₀ - r) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
        have h4 : (r₀ - r) ^ 2 = (r - r₀) ^ 2 := by ring
        rw [← h4]
        exact h3
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Feat ====================

section

/-!
# The features as pure tensors

Zhou, Suzuki, arXiv:2611.05813, §4.1 (15)–(16): the feature `Φ_{j,p}(x) = √n a_{j,p} C_j(x)
ψ_j(x)^{⊗p}` lives in block `(j, p)` of the coefficient space, where it is a multiple of the pure
tensor whose slot `m` carries the direction of the block of `x` at the level of `m`
(`blockProj_feat_self`).

* `quad_vanish`: if `‖Λ (T y')‖ ≤ C ‖y' − y‖²` near `y` for a continuous linear `Λ`, then `Λ`
  annihilates `T y` and every `D_v T (y)` (the derivative being `0` by convention when `T` is not
  differentiable at `y`). This replaces explicit formulas for the derivatives of the features.
* `feat_zero_of_Ccut`: at a zero of the cutoff, the feature and its derivatives vanish
  (first step of the proof of Lemma 5.8, p. 43).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## Sums in Euclidean spaces -/

lemma inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ k, x k * x k := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]

lemma inner_eq_of_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u v : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ = 1 - ‖v - u‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real v u
  rw [hu, hv, real_inner_comm] at h
  linarith

lemma norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : ‖v‖⁻¹ - ‖u‖⁻¹ = (‖u‖ - ‖v‖) / (‖v‖ * ‖u‖) := inv_sub_inv hvn.ne' hun.ne'
    have h3 : |‖u‖ - ‖v‖| ≤ ‖v - u‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v u
    rw [e2, abs_div, abs_of_pos (mul_pos hvn hun), div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hvn hun) hun]
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos hvn hun).le]
  have h2 : ‖‖u‖⁻¹ • (v - u)‖ = ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  calc ‖‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (v - u)‖ + ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖v - u‖ / ‖u‖ + ‖v - u‖ / ‖u‖ := by rw [h2]; linarith
    _ = 2 * ‖v - u‖ / ‖u‖ := by ring

variable {n : ℕ}

/-! ## Blocks and directions -/

lemma blk_apply (x : Point (dn n)) (l : Lvl n) (a : Fin n) :
    blk x l a = x (finProdFinEquiv (l, a)) := rfl

lemma blk_sub (x y : Point (dn n)) (l : Lvl n) : blk (x - y) l = blk x l - blk y l := by
  ext a
  show (x - y) (finProdFinEquiv (l, a)) = x (finProdFinEquiv (l, a)) - y (finProdFinEquiv (l, a))
  rfl

lemma norm_blk_le (x : Point (dn n)) (l : Lvl n) : ‖blk x l‖ ≤ ‖x‖ := by
  have h : ‖blk x l‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have h1 : ∑ k : Fin (dn n), x k * x k =
        ∑ q : Lvl n × Fin n, x (finProdFinEquiv q) * x (finProdFinEquiv q) :=
      (Equiv.sum_comp finProdFinEquiv (fun k : Fin ((hh n + 1) * n) => x k * x k)).symm
    rw [h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun l' : Lvl n => ∑ a, x (finProdFinEquiv (l', a)) * x (finProdFinEquiv (l', a)))
      (fun l' _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (Finset.mem_univ l)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma norm_blk_sub_le (x y : Point (dn n)) (l : Lvl n) : ‖blk y l - blk x l‖ ≤ ‖y - x‖ := by
  rw [← blk_sub]
  exact norm_blk_le _ _

lemma norm_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) : ‖dir x l‖ = 1 := by
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma norm_dir_le (x : Point (dn n)) (l : Lvl n) : ‖dir x l‖ ≤ 1 := by
  by_cases h : blk x l = 0
  · unfold dir
    rw [h, smul_zero, norm_zero]
    exact zero_le_one
  · exact (norm_dir h).le

lemma norm_dir_sub_le {x y : Point (dn n)} {l : Lvl n} (hx : blk x l ≠ 0) (hy : blk y l ≠ 0) :
    ‖dir y l - dir x l‖ ≤ 2 * ‖y - x‖ / ‖blk x l‖ :=
  (norm_normalize_sub_le hx hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_blk_sub_le x y l) zero_le_two) (norm_nonneg _))

/-- The direction of level `l`, as a function of the coordinate. -/
noncomputable def uvec (x : Point (dn n)) (l : ℕ) : Fin n → ℝ := fun c => extendDirs (dir x) l c

lemma uvec_of_lt (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (c : Fin n) :
    uvec x l c = dir x ⟨l, hl⟩ c := by
  unfold uvec extendDirs
  rw [dif_pos hl]

lemma sum_uvec_mul (x y : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) :
    ∑ c, uvec x l c * uvec y l c = ⟪dir x ⟨l, hl⟩, dir y ⟨l, hl⟩⟫ := by
  rw [inner_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [uvec_of_lt x hl, uvec_of_lt y hl]

lemma uvec_isUnitVec (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (hx : blk x ⟨l, hl⟩ ≠ 0) :
    IsUnitVec (uvec x l) := by
  unfold IsUnitVec
  rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq, norm_dir hx, one_pow]

lemma sum_uvec_sq_le (x : Point (dn n)) (l : ℕ) : ∑ c, uvec x l c * uvec x l c ≤ 1 := by
  by_cases hl : l < hh n + 1
  · rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (norm_dir_le _ _)
  · have h : ∀ c, uvec x l c = 0 := fun c => by
      unfold uvec extendDirs
      rw [dif_neg hl]
      rfl
    simp [h]

/-! ## The blocks of the coefficient space -/

/-- The component of a coefficient vector in block `(j, p)`. -/
noncomputable def blockProj (j : Lvl n) (p : Deg n) :
    Coef n →ₗ[ℝ] Ten (Fin (p.1 * S n j)) n where
  toFun X := WithLp.toLp 2 fun ι => X ⟨(j, p), ι⟩
  map_add' X Y := by
    ext ι
    simp
  map_smul' r X := by
    ext ι
    simp

lemma blockProj_apply (j : Lvl n) (p : Deg n) (X : Coef n) (ι : Fin (p.1 * S n j) → Fin n) :
    blockProj j p X ι = X ⟨(j, p), ι⟩ := rfl

/-- The directions carried by the slots of block `(j, p)` at the point `x`. -/
noncomputable def vfield (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    Fin (p.1 * S n j) → Fin n → ℝ := fun m => uvec x (lvl j p m)

/-- In its own block the feature is a multiple of a pure tensor. -/
lemma blockProj_feat_self (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    blockProj j p (feat j p x) =
      (Real.sqrt n * aa n j p * Ccut j x) • pureT (vfield j p x) := by
  ext ι
  rw [blockProj_apply, PiLp.smul_apply, smul_eq_mul, pureT_apply]
  simp [feat, tensorPow, vfield, uvec, lvl]

lemma blockProj_feat_ne {j j' : Lvl n} {p p' : Deg n} (h : (j', p') ≠ (j, p))
    (x : Point (dn n)) : blockProj j' p' (feat j p x) = 0 := by
  ext ι
  rw [blockProj_apply]
  simp [feat, h]

lemma inner_eq_sum_blocks (X Y : Coef n) :
    ⟪X, Y⟫ = ∑ b : Lvl n × Deg n, ⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫ := by
  rw [inner_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_ten]
  rfl

lemma norm_sq_eq_sum_blocks (X : Coef n) :
    ‖X‖ ^ 2 = ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_blocks]
  exact Finset.sum_congr rfl fun b _ => real_inner_self_eq_norm_sq _

lemma norm_pureT_le_one {M : Type*} [Fintype M] [DecidableEq M] {v : M → Fin n → ℝ}
    (hv : ∀ m, ∑ c, v m c * v m c ≤ 1) : ‖pureT v‖ ≤ 1 := by
  have h : ‖pureT v‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_le_one (fun m _ => Finset.sum_nonneg fun c _ => mul_self_nonneg _)
      (fun m _ => hv m)
  have h0 := norm_nonneg (pureT v)
  nlinarith

lemma norm_feat_le (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    ‖feat j p x‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
  have h1 : ‖feat j p x‖ ^ 2 = ‖blockProj j p (feat j p x)‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks]
    refine Finset.sum_eq_single (j, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, norm_zero]
    simp
  have h2 : ‖blockProj j p (feat j p x)‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
    rw [blockProj_feat_self, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity)
      (norm_pureT_le_one fun m => sum_uvec_sq_le x _)
  have h3 : ‖feat j p x‖ ^ 2 ≤ (Real.sqrt n * |aa n j p| * |Ccut j x|) ^ 2 := by
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  exact le_of_sq_le_sq h3 (by positivity)

/-! ## The cutoff `C_j` -/

lemma Ccut_nonneg (j : Lvl n) (x : Point (dn n)) : 0 ≤ Ccut j x :=
  Finset.prod_nonneg fun _ _ => chiCut_nonneg _

lemma Ccut_le_factor (j : Lvl n) (x : Point (dn n)) {l : Lvl n} (hl : j ≤ l) :
    Ccut j x ≤ chiCut (‖blk x l‖ / Real.sqrt n) := by
  unfold Ccut
  have hm : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l') := by simp [hl]
  rw [← Finset.mul_prod_erase _ _ hm]
  exact mul_le_of_le_one_right (chiCut_nonneg _)
    (Finset.prod_le_one (fun _ _ => chiCut_nonneg _) (fun _ _ => chiCut_le_one _))

lemma factor_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : chiCut (‖blk x l‖ / Real.sqrt n) ≠ 0 := by
  intro h0
  apply h
  unfold Ccut
  exact Finset.prod_eq_zero
    (by simp [hl] : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l')) h0

lemma blk_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : blk x l ≠ 0 := by
  intro h0
  apply factor_ne_zero_of_Ccut_ne h hl
  rw [h0, norm_zero, zero_div]
  exact chiCut_of_le (by norm_num)

lemma Ccut_ne_of_le {i j : Lvl n} (hji : j ≤ i) {x : Point (dn n)} (h : Ccut j x ≠ 0) :
    Ccut i x ≠ 0 := by
  unfold Ccut
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact factor_ne_zero_of_Ccut_ne h (hji.trans (Finset.mem_filter.1 hl).2)

/-! ## Vanishing to second order -/

/-- If `Λ ∘ T` is of second order at `y`, then `Λ` annihilates `T y` and the derivatives of `T`
at `y`. -/
lemma quad_vanish {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E → F) (Λ : F →L[ℝ] G) (y : E) (C : ℝ)
    (h : ∀ᶠ y' in nhds y, ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2) :
    Λ (T y) = 0 ∧ ∀ v, Λ (fderiv ℝ T y v) = 0 := by
  have h0 : Λ (T y) = 0 := by
    have h1 := h.self_of_nhds
    simpa using h1
  refine ⟨h0, fun v => ?_⟩
  by_cases hd : DifferentiableAt ℝ T y
  · have h1 : HasFDerivAt (⇑Λ ∘ T) (Λ.comp (fderiv ℝ T y)) y :=
      Λ.hasFDerivAt.comp y hd.hasFDerivAt
    have h2 : HasFDerivAt (⇑Λ ∘ T) (0 : E →L[ℝ] G) y := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hball : ∀ᶠ y' in nhds y, ‖y' - y‖ < ε / (|C| + 1) := by
        have hmem : Metric.ball y (ε / (|C| + 1)) ∈ nhds y :=
          Metric.ball_mem_nhds y (by positivity)
        filter_upwards [hmem] with y' hy'
        rwa [Metric.mem_ball, dist_eq_norm] at hy'
      filter_upwards [h, hball] with y' hy' hb
      show ‖Λ (T y') - Λ (T y) - 0‖ ≤ ε * ‖y' - y‖
      rw [h0, sub_zero, sub_zero]
      have e : (|C| + 1) * (ε / (|C| + 1)) = ε := by
        field_simp
      have h3 : |C| * ‖y' - y‖ ≤ ε := by
        calc |C| * ‖y' - y‖ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
              mul_le_mul (by linarith) hb.le (norm_nonneg _) (by positivity)
          _ = ε := e
      calc ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2 := hy'
        _ ≤ |C| * ‖y' - y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
        _ = |C| * ‖y' - y‖ * ‖y' - y‖ := by ring
        _ ≤ ε * ‖y' - y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h3 := h1.unique h2
    have h4 := congrArg (fun L : E →L[ℝ] G => L v) h3
    simpa using h4
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-- At a zero of the cutoff `C_j` the feature `Φ_{j,p}` and its derivatives vanish. -/
lemma feat_zero_of_Ccut (j : Lvl n) (p : Deg n) {y : Point (dn n)} (hy : Ccut j y = 0) :
    feat j p y = 0 ∧ ∀ v, fderiv ℝ (feat j p) y v = 0 := by
  have hq := quad_vanish (feat j p) (ContinuousLinearMap.id ℝ (Coef n)) y
    (Real.sqrt n * |aa n j p| * (Cg / n)) (Filter.Eventually.of_forall fun y' => ?_)
  · simpa using hq
  rw [ContinuousLinearMap.id_apply]
  have h1 := norm_feat_le j p y'
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, Real.sqrt_zero, zero_mul] at h1 ⊢
    exact h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Ccut at hy
  obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.1 hy
  have hjl : j ≤ l := (Finset.mem_filter.1 hl).2
  have h2 : Ccut j y' ≤ Cg / n * ‖y' - y‖ ^ 2 := by
    have h3 := (Ccut_le_factor j y' hjl).trans (chiCut_le_sq_of_zero hl0)
    have h4 : (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 ≤ ‖y' - y‖ ^ 2 / n := by
      rw [← sub_div, div_pow, Real.sq_sqrt hnpos.le]
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      have h5 : |‖blk y' l‖ - ‖blk y l‖| ≤ ‖y' - y‖ :=
        (abs_norm_sub_norm_le _ _).trans (norm_blk_sub_le y y' l)
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rwa [sq_abs] at h6
    calc Ccut j y' ≤ Cg * (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 := h3
      _ ≤ Cg * (‖y' - y‖ ^ 2 / n) := mul_le_mul_of_nonneg_left h4 Cg_pos.le
      _ = Cg / n * ‖y' - y‖ ^ 2 := by ring
  rw [abs_of_nonneg (Ccut_nonneg j y')] at h1
  calc ‖feat j p y'‖ ≤ Real.sqrt n * |aa n j p| * Ccut j y' := h1
    _ ≤ Real.sqrt n * |aa n j p| * (Cg / n * ‖y' - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Family.Smooth ====================

section

/-!
# Smoothness of the features (Lemmas 4.1 and 4.3)

Zhou, Suzuki, arXiv:2611.05813, §4.1–4.2: the cutoff `C_i` and the features `Φ_{i,p}` are smooth
functions of the point, and the field `H_i(x) = ⟨Ξ, Φ_i(x)⟩` is a linear function of the
coefficients with `⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩` (Lemma 4.3).

The feature is smooth on the open set where the blocks `x_i, …, x_h` are nonzero, as a product of
smooth functions, and vanishes identically near a point with a zero block, because `χ = 0` on
`[0, 0.65]`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## The fixed smooth functions -/

lemma bumpRho_eq : bumpRho = expNegInvGlue := by
  funext t
  unfold bumpRho expNegInvGlue
  by_cases h : 0 < t
  · rw [if_pos h, if_neg (not_le.2 h)]
    congr 1
    rw [neg_div, one_div]
  · rw [if_neg h, if_pos (not_lt.1 h)]

lemma contDiff_bumpRho : ContDiff ℝ ∞ bumpRho := by
  rw [bumpRho_eq]
  exact expNegInvGlue.contDiff

lemma contDiff_Gcut : ContDiff ℝ ∞ Gcut := by
  have h : Gcut = fun a => bumpRho a / (bumpRho a + bumpRho (1 / 20 - a)) := rfl
  rw [h]
  refine ContDiff.div contDiff_bumpRho
    (contDiff_bumpRho.add (contDiff_bumpRho.comp (contDiff_const.sub contDiff_id))) fun a => ?_
  by_cases ha : 0 < a
  · exact (add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos (bumpRho_nonneg _)
      (bumpRho_pos (by linarith [not_lt.1 ha]))).ne'

lemma contDiff_chiCut : ContDiff ℝ ∞ chiCut := by
  have h : chiCut = fun r => Gcut (r - 0.65) * Gcut (1 - r) := funext chiCut_eq
  rw [h]
  exact (contDiff_Gcut.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_Gcut.comp (contDiff_const.sub contDiff_id))

variable {n : ℕ}

/-! ## Blocks, the cutoff and the directions -/

/-- `x ↦ x_l` as a continuous linear map. -/
noncomputable def blkL (l : Lvl n) : Point (dn n) →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => blk x l
      map_add' := fun x y => by
        ext a
        show (x + y) (finProdFinEquiv (l, a)) =
          x (finProdFinEquiv (l, a)) + y (finProdFinEquiv (l, a))
        rfl
      map_smul' := fun r x => by
        ext a
        show (r • x) (finProdFinEquiv (l, a)) = r * x (finProdFinEquiv (l, a))
        rfl }

lemma blkL_apply (l : Lvl n) (x : Point (dn n)) : blkL l x = blk x l := rfl

lemma contDiff_blk (l : Lvl n) : ContDiff ℝ ∞ fun x : Point (dn n) => blk x l :=
  (blkL l).contDiff

/-- Near a point with a zero block the cutoff of that block vanishes. -/
lemma eventually_chiCut_blk_eq_zero {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, chiCut (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact chiCut_of_le (by norm_num)
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (0.65 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine chiCut_of_le ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_chiCut_blk (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => chiCut (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_chiCut_blk_eq_zero h)
  · exact contDiff_chiCut.contDiffAt.comp x
      ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-- The cutoff `C_j` is smooth. -/
theorem contDiff_Ccut (j : Lvl n) : ContDiff ℝ ∞ (Ccut j) := by
  have h : Ccut j = fun x : Point (dn n) => ∏ l ∈ Finset.univ.filter (fun l : Lvl n => j ≤ l),
      chiCut (‖blk x l‖ / Real.sqrt n) := rfl
  rw [h]
  exact contDiff_prod fun l _ => contDiff_chiCut_blk l

/-- Near a point with a zero block of level `≥ j` the cutoff `C_j` vanishes. -/
lemma eventually_Ccut_eq_zero {j : Lvl n} {x : Point (dn n)} {l : Lvl n} (hl : j ≤ l)
    (h : blk x l = 0) : ∀ᶠ x' in nhds x, Ccut j x' = 0 := by
  filter_upwards [eventually_chiCut_blk_eq_zero h] with x' hx'
  exact le_antisymm ((Ccut_le_factor j x' hl).trans hx'.le) (Ccut_nonneg j x')

lemma contDiffAt_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) :
    ContDiffAt ℝ ∞ (fun x' : Point (dn n) => dir x' l) x := by
  have hb : ContDiffAt ℝ ∞ (fun x' : Point (dn n) => blk x' l) x := (contDiff_blk l).contDiffAt
  exact ((hb.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hb

/-! ## The features -/

/-- **Lemma 4.1 for the features.** `Φ_{i,p}` is smooth. -/
theorem contDiff_feat (i : Lvl n) (p : Deg n) : ContDiff ℝ ∞ (feat i p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∀ l : Lvl n, i ≤ l → blk x l ≠ 0
  · rw [contDiffAt_euclidean]
    rintro ⟨⟨j', p'⟩, ι⟩
    by_cases hb : (j', p') = (i, p)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun x' =>
          Real.sqrt n * aa n j' p' * Ccut j' x' *
            ∏ m : Fin (p'.1 * S n j'), extendDirs (dir x')
              ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m) := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_pos hb]
        rfl
      rw [hc]
      have hji : j' = i := (Prod.ext_iff.1 hb).1
      refine (contDiffAt_const.mul (contDiff_Ccut j').contDiffAt).mul
        (contDiffAt_prod fun m _ => ?_)
      have hL : lvl j' p' m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j' p' m)
      have hf : (fun x' : Point (dn n) => extendDirs (dir x')
          ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m)) =
          fun x' => dir x' ⟨lvl j' p' m, hL⟩ (ι m) := by
        funext x'
        unfold extendDirs
        rw [dif_pos (show (j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j') < hh n + 1 from hL)]
        rfl
      rw [hf]
      have hle : i ≤ (⟨lvl j' p' m, hL⟩ : Lvl n) := by
        rw [← hji]
        exact le_lvl j' p' m
      exact contDiffAt_euclidean.1 (contDiffAt_dir (hx _ hle)) (ι m)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun _ => 0 := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_neg hb]
      rw [hc]
      exact contDiffAt_const
  · obtain ⟨l, hl'⟩ := not_forall.1 hx
    obtain ⟨hl, h0'⟩ := Classical.not_imp.1 hl'
    have h0 : blk x l = 0 := not_not.1 h0'
    have hev : feat i p =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [eventually_Ccut_eq_zero hl h0] with x' hx'
      exact (feat_zero_of_Ccut i p hx').1
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma differentiable_feat (i : Lvl n) (p : Deg n) : Differentiable ℝ (feat i p) :=
  (contDiff_feat i p).differentiable (by simp)

theorem contDiff_featLevel (i : Lvl n) : ContDiff ℝ ∞ (featLevel i) := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_feat i p

lemma differentiable_featLevel (i : Lvl n) : Differentiable ℝ (featLevel i) :=
  (contDiff_featLevel i).differentiable (by simp)

lemma fderiv_featLevel (i : Lvl n) (y v : Point (dn n)) :
    fderiv ℝ (featLevel i) y v = ∑ p : Deg n, fderiv ℝ (feat i p) y v := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h, fderiv_fun_sum fun p _ => (differentiable_feat i p) y]
  simp

/-! ## The field -/

/-- **Lemma 4.3.** The field of level `i` is differentiable in the point, with
`⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩`. -/
theorem inner_gradient_field (Ξ : Coef n) (i : Lvl n) (y v : Point (dn n)) :
    ⟪gradient (field Ξ i) y, v⟫ = ⟪Ξ, fderiv ℝ (featLevel i) y v⟫ := by
  have hΦ : HasFDerivAt (featLevel i) (fderiv ℝ (featLevel i) y) y :=
    (differentiable_featLevel i y).hasFDerivAt
  have hf : HasFDerivAt (field Ξ i) ((innerSL ℝ Ξ).comp (fderiv ℝ (featLevel i) y)) y :=
    (innerSL ℝ Ξ).hasFDerivAt.comp y hΦ
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, hf.fderiv]
  rfl

lemma differentiable_field (Ξ : Coef n) (i : Lvl n) : Differentiable ℝ (field Ξ i) := fun y =>
  ((innerSL ℝ Ξ).hasFDerivAt.comp y
    (differentiable_featLevel i y).hasFDerivAt).differentiableAt

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Params ====================

section

/-!
# Asymptotics of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1 and (61): `h = ⌊(log n)^{1/3}/32⌋`, `Q = 2^{h+1}`,
`P = Q^64`, `K = Q^74`. Everything is expressed through `t_n = (log n)^{1/3}`, which tends to
infinity: `exp(t/64) ≤ Q ≤ exp(t/32 + 1)` and `n^ε = exp(ε t³)`. Hence `h → ∞`, every fixed power
of `Q` is `n^{o(1)}`, so is `Q^{a(h+1)}`, and `Q` dominates every multiple of `log n`.
-/

open Filter
open scoped Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

/-- `t_n = (log n)^{1/3}`. -/
def tt (n : ℕ) : ℝ := Real.log n ^ ((1 : ℝ) / 3)

lemma tt_nonneg (n : ℕ) : 0 ≤ tt n := Real.rpow_nonneg (Real.log_natCast_nonneg n) _

lemma tt_pow_three (n : ℕ) : tt n ^ 3 = Real.log n := by
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
  norm_num

lemma tendsto_tt : Tendsto tt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma hh_eq (n : ℕ) : hh n = ⌊tt n / 32⌋₊ := rfl

lemma hh_le (n : ℕ) : (hh n : ℝ) ≤ tt n / 32 := by
  rw [hh_eq]
  exact Nat.floor_le (div_nonneg (tt_nonneg n) (by norm_num))

lemma lt_hh_add_one (n : ℕ) : tt n / 32 < (hh n : ℝ) + 1 := by
  rw [hh_eq]
  exact Nat.lt_floor_add_one _

lemma QQ_cast (n : ℕ) : (QQ n : ℝ) = 2 ^ (hh n + 1) := by simp [QQ]

lemma two_le_QQ (n : ℕ) : 2 ≤ QQ n := by
  unfold QQ
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (hh n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma QQ_pos (n : ℕ) : 0 < QQ n := lt_of_lt_of_le (by norm_num) (two_le_QQ n)

lemma hh_succ_le_QQ (n : ℕ) : hh n + 1 ≤ QQ n := by
  unfold QQ
  exact Nat.lt_two_pow_self.le

lemma two_pow_le_QQ {N n : ℕ} (h : N ≤ hh n) : 2 ^ (N + 1) ≤ QQ n := by
  unfold QQ
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

/-- `Q ≤ exp(t/32 + 1)`. -/
lemma QQ_le_exp (n : ℕ) : (QQ n : ℝ) ≤ Real.exp (tt n / 32 + 1) := by
  rw [QQ_cast]
  calc (2 : ℝ) ^ (hh n + 1) ≤ Real.exp 1 ^ (hh n + 1) :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_one _
    _ = Real.exp (((hh n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
    _ ≤ Real.exp (tt n / 32 + 1) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [hh_le n]

/-- `exp(t/64) ≤ Q`. -/
lemma exp_le_QQ (n : ℕ) : Real.exp (tt n / 64) ≤ QQ n := by
  rw [QQ_cast]
  calc Real.exp (tt n / 64) ≤ Real.exp (((hh n + 1 : ℕ) : ℝ) * (1 / 2)) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [lt_hh_add_one n]
    _ = Real.exp (1 / 2) ^ (hh n + 1) := Real.exp_nat_mul _ _
    _ ≤ 2 ^ (hh n + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _

/-- `n^ε = exp(ε t³)`. -/
lemma rpow_natCast_eq_exp {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    (n : ℝ) ^ ε = Real.exp (ε * tt n ^ 3) := by
  rw [tt_pow_three, Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]

/-- `h → ∞`. -/
lemma eventually_le_hh (N : ℕ) : ∀ᶠ n in atTop, N ≤ hh n := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (32 * (N : ℝ))] with n hn
  rw [hh_eq]
  apply Nat.le_floor
  linarith

/-- Every fixed power of `Q` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ a ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (2 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 2 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ a ≤ Real.exp (tt n / 32 + 1) ^ a :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp ((a : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        have h1 : (a : ℝ) * (tt n / 32 + 1) ≤ 2 * a * tt n := by nlinarith
        have h2 : 2 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 2 * (a : ℝ) * tt n ≤ ε * tt n * tt n :=
          mul_le_mul_of_nonneg_right h2 (tt_nonneg n)
        have h4 : 0 ≤ ε * tt n ^ 2 * (tt n - 1) :=
          mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (sub_nonneg.2 ht1)
        nlinarith

/-- `Q^{a(h+1)}` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_hh_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (4 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 4 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hh1 : (hh n : ℝ) + 1 ≤ 2 * tt n := by linarith [hh_le n]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ Real.exp (tt n / 32 + 1) ^ (a * (hh n + 1)) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((a * (hh n + 1) : ℕ) : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h0 : tt n / 32 + 1 ≤ 2 * tt n := by linarith
        have h1 : (a : ℝ) * ((hh n : ℝ) + 1) * (tt n / 32 + 1) ≤ a * (2 * tt n) * (2 * tt n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh1 ha) h0 (by linarith)
            (by positivity)
        have h2 : 4 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 4 * (a : ℝ) * tt n ^ 2 ≤ ε * tt n * tt n ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        nlinarith

/-- `Q` dominates every multiple of `log n`. -/
lemma eventually_mul_log_le_QQ (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (QQ n : ℝ) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 0 (256 ^ 4 * C))] with n ht
  have ht0 : 0 ≤ tt n := tt_nonneg n
  have ht2 : 256 ^ 4 * C ≤ tt n := le_trans (le_max_right _ _) ht
  have h1 : tt n / 256 + 1 ≤ Real.exp (tt n / 256) := Real.add_one_le_exp _
  have h2 : (tt n / 256) ^ 4 ≤ Real.exp (tt n / 256) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h3 : Real.exp (tt n / 256) ^ 4 = Real.exp (tt n / 64) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := by
    have h5 : C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 :=
      mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; linarith)
        (by positivity)
    calc C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 := h5
      _ = (tt n / 256) ^ 4 := by ring
  rw [← tt_pow_three]
  calc C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := h4
    _ ≤ Real.exp (tt n / 64) := by rw [← h3]; exact h2
    _ ≤ QQ n := exp_le_QQ n

end

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Beta ====================

section

/-!
# A lower bound for the amplitudes `β_i`

Zhou, Suzuki, arXiv:2611.05813, (18) and Proposition 4.2 (3) (pp. 26–28): with
`β_0 = η_* λ` and `β_i = η_* λ (Σ_{j<i} D_j/β_j)^{-1}`, every `β_i`, `i ≤ h`, is at least `n^{-1/16}`
for all large `n`.

The recursion gives `s_{i+1} = s_i (1 + D_i/θ)` for `i ≥ 1`, where `s_i = Σ_{j<i} D_j/β_j` and
`θ = η_* λ`. Each `D_j` is at most `C_g Q^{458 + 296(h+1)}` (`DD_le`), so `β_i ≥ θ ρ^{-i}` with
`ρ = 2 C_g Q^{458 + 296(h+1)}/θ` (`beta_ge`), and `ρ^h/θ ≤ Q^{462(h+1)} Q^{296(h+1)²}`, where the
second factor is at most `n^{1/20}` because `Q^{(h+1)²} = 2^{(h+1)³}` and `(h+1)³ ≤ log n / 13824`
for large `n`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-- `Q^{296(h+1)²} ≤ n^{1/20}` for large `n`. -/
lemma eventually_QQ_pow_hh_sq_le :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop 96, eventually_ge_atTop 1] with n ht hn
  have ht0 := tt_nonneg n
  have hh1 : (hh n : ℝ) + 1 ≤ tt n / 24 := by linarith [hh_le n]
  have hq : tt n / 32 + 1 ≤ tt n / 24 := by linarith
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2)
      ≤ Real.exp (tt n / 32 + 1) ^ (296 * (hh n + 1) ^ 2) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((296 * (hh n + 1) ^ 2 : ℕ) : ℝ) * (tt n / 32 + 1)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 / 20 * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h1 : ((hh n : ℝ) + 1) ^ 2 ≤ (tt n / 24) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hh1 2
        have h2 : 296 * ((hh n : ℝ) + 1) ^ 2 * (tt n / 32 + 1) ≤
            296 * (tt n / 24) ^ 2 * (tt n / 24) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hq (by positivity)
            (by positivity)
        have h3 : 296 * (tt n / 24) ^ 2 * (tt n / 24) = 296 / 13824 * tt n ^ 3 := by ring
        have h4 : (0 : ℝ) ≤ tt n ^ 3 := by positivity
        nlinarith

/-- Every constant is eventually below `Q`. -/
lemma eventually_const_le_QQ (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ (QQ n : ℝ) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_le_hh N] with n hn
  have h1 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
  have h2 : ((2 ^ (N + 1) : ℕ) : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_pow_le_QQ hn
  push_cast at h2
  linarith

lemma sum_pow_le {K : ℝ} (hK : 2 ≤ K) (m : ℕ) : ∑ k ∈ Finset.range m, K ^ k ≤ K ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ K ^ m := by positivity
    nlinarith

lemma one_le_sum_pow {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ∑ k ∈ Finset.range m, K ^ k := by
  have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have h1 := Finset.single_le_sum (f := fun k => K ^ k) (fun k _ => pow_nonneg hK k) h0
  simpa using h1

section Bounds

variable (n : ℕ)

lemma QQ_two_le : (2 : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_le_QQ n

lemma PP_cast : (PP n : ℝ) = (QQ n : ℝ) ^ 64 := by simp [PP]

lemma KK_cast : (KK n : ℝ) = (QQ n : ℝ) ^ 74 := by simp [KK]

lemma hh_succ_le_QQ_real : (hh n : ℝ) + 1 ≤ (QQ n : ℝ) := by
  exact_mod_cast hh_succ_le_QQ n

/-- The partial sums `Σ_{k<m} K^k`, `1 ≤ m ≤ h + 1`, lie between `1` and `Q^{74(h+1)}`. -/
lemma sumK_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ hh n + 1) :
    1 ≤ ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ∧
      ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ≤ (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hK : (2 : ℝ) ≤ (KK n : ℝ) := by
    rw [KK_cast]
    calc (2 : ℝ) ≤ (QQ n : ℝ) ^ 1 := by rw [pow_one]; exact hQ
      _ ≤ (QQ n : ℝ) ^ 74 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨one_le_sum_pow (by linarith) hm1, (sum_pow_le hK m).trans ?_⟩
  rw [KK_cast, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 74 hm)

/-- `0 < log(2 P S) ≤ Q^{65 + 74(h+1)}` and `0 < log(2P) ≤ Q^65`. -/
lemma log_bounds {Sr : ℝ} (hS1 : 1 ≤ Sr) (hS : Sr ≤ (QQ n : ℝ) ^ (74 * (hh n + 1))) :
    0 < Real.log (2 * PP n * Sr) ∧
      Real.log (2 * PP n * Sr) ≤ (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hP1 : (1 : ℝ) ≤ (PP n : ℝ) := by
    rw [PP_cast]
    exact one_le_pow₀ (by linarith)
  have h1 : (2 : ℝ) ≤ 2 * PP n * Sr := by nlinarith
  refine ⟨Real.log_pos (by linarith), ?_⟩
  calc Real.log (2 * PP n * Sr) ≤ 2 * PP n * Sr := Real.log_le_self (by linarith)
    _ ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 * (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
        rw [PP_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hQ (by positivity)) hS (by linarith)
          (by positivity)
    _ = (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by ring

end Bounds

/-- `0 < D_j ≤ C_g Q^{458 + 296(h+1)}`. -/
lemma DD_le (c : Consts) (hCg : 1 ≤ c.Cg) (n j : ℕ) :
    0 < DD c n j ∧ DD c n j ≤ c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - j + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hSr] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  have hP : (PP n : ℝ) ^ 5 = (QQ n : ℝ) ^ 320 := by rw [PP_cast, ← pow_mul]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  -- `√log(2P)`
  have hlogP := log_bounds n (le_refl (1 : ℝ)) (one_le_pow₀ hQ1)
  rw [mul_one] at hlogP
  have hsq0 : 0 < Real.sqrt (Real.log (2 * PP n)) := Real.sqrt_pos.2 hlogP.1
  have hsq : Real.sqrt (Real.log (2 * PP n)) ≤ (QQ n : ℝ) ^ 65 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := by
      have h2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * PP n)
      have h3 : 2 * (PP n : ℝ) ≤ (QQ n : ℝ) ^ 65 := by
        rw [PP_cast]
        calc 2 * (QQ n : ℝ) ^ 64 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 :=
              mul_le_mul_of_nonneg_right hQ (by positivity)
          _ = (QQ n : ℝ) ^ 65 := by ring
      linarith
    have h4 : (1 : ℝ) ≤ (QQ n : ℝ) ^ 65 := one_le_pow₀ hQ1
    calc Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := h1
      _ = (QQ n : ℝ) ^ 65 * 1 := (mul_one _).symm
      _ ≤ (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 65 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = ((QQ n : ℝ) ^ 65) ^ 2 := (sq _).symm
  have h100 : (100 : ℝ) ≤ (QQ n : ℝ) ^ 7 := by
    calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
      _ ≤ (QQ n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hQ 7
  have hS3 : Sr ^ 3 ≤ ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hS 3
  have hDD : DD c n j = c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 * Real.log (2 * PP n * Sr) := by
    unfold DD epsG
    rw [hSr, hm]
    ring
  have hCg0 : 0 < c.Cg := by linarith
  rw [hDD, hP]
  constructor
  · have hS0 : 0 < Sr := by linarith
    positivity
  · calc c.Cg * (QQ n : ℝ) ^ 320 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 * Sr ^ 3 *
          Real.log (2 * PP n * Sr)
        ≤ c.Cg * (QQ n : ℝ) ^ 320 * (QQ n : ℝ) * (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 7 *
          ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
          have hS0 : 0 ≤ Sr := by linarith
          gcongr
      _ = c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by ring

/-- The recursion for `β`: `β_i ≥ θ ρ^{-i}` when `1 + D_j/θ ≤ ρ` for every `j`. -/
lemma beta_ge (c : Consts) (n : ℕ) {θ ρ : ℝ} (hθ : θ = c.eta * lamN c n) (hθ0 : 0 < θ)
    (hD : ∀ j, 0 < DD c n j) (hρ : ∀ j, 1 + DD c n j / θ ≤ ρ) (i : ℕ) :
    θ / ρ ^ i ≤ beta c n i := by
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).le hθ0.le
    linarith
  have hρ0 : 0 < ρ := by linarith
  have key : ∀ i : ℕ, 0 < (betaAux c n (i + 1)).2 ∧ (betaAux c n (i + 1)).2 ≤ ρ ^ (i + 1) ∧
      (betaAux c n (i + 1)).1 = θ / (betaAux c n (i + 1)).2 := by
    intro i
    induction i with
    | zero =>
      have e : betaAux c n 1 = (θ * (0 + DD c n 0 / θ)⁻¹, 0 + DD c n 0 / θ) := by
        rw [hθ]
        rfl
      rw [e]
      have h2 : 0 < DD c n 0 / θ := div_pos (hD 0) hθ0
      refine ⟨by simpa using h2, ?_, ?_⟩
      · rw [zero_add, pow_one]
        linarith [hρ 0]
      · exact (div_eq_mul_inv _ _).symm
    | succ i ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (betaAux c n (i + 1)).2 := ⟨_, rfl⟩
      rw [← hs] at ih1 ih2 ih3
      have e : betaAux c n (i + 1 + 1) =
          (θ * (s + DD c n (i + 1) / (betaAux c n (i + 1)).1)⁻¹,
            s + DD c n (i + 1) / (betaAux c n (i + 1)).1) := by
        rw [hθ, hs]
        rfl
      rw [e, ih3]
      have e2 : s + DD c n (i + 1) / (θ / s) = s * (1 + DD c n (i + 1) / θ) := by
        field_simp
      rw [e2]
      have h3 : 0 < 1 + DD c n (i + 1) / θ := by
        have := div_pos (hD (i + 1)) hθ0
        linarith
      refine ⟨mul_pos ih1 h3, ?_, ?_⟩
      · rw [pow_succ]
        exact mul_le_mul ih2 (hρ (i + 1)) h3.le (by positivity)
      · exact (div_eq_mul_inv _ _).symm
  cases i with
  | zero =>
    have e : beta c n 0 = θ := by
      rw [hθ]
      rfl
    rw [e, pow_zero, div_one]
  | succ i =>
    obtain ⟨h1, h2, h3⟩ := key i
    have e : beta c n (i + 1) = (betaAux c n (i + 1)).1 := rfl
    rw [e, h3]
    exact div_le_div_of_nonneg_left hθ0.le h1 h2

/-- **The amplitudes are at least `n^{-1/16}`** (Proposition 4.2 (3) of the source, for every
level). -/
theorem eventually_beta_ge (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ≤ hh n → (n : ℝ) ^ (-((1 : ℝ) / 16)) ≤ beta c n i := by
  filter_upwards [eventually_QQ_pow_hh_sq_le,
    eventually_QQ_pow_hh_le 462 (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_const_le_QQ (2 * c.Cg), eventually_const_le_QQ (1 / (c.eta * c.lam)),
    eventually_ge_atTop 1] with n hsq hlin hA1 hA2 hn i hi
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hh n + 1 := ⟨_, rfl⟩
  rw [← hH] at hsq hlin
  have hHQ : (H : ℝ) ≤ (QQ n : ℝ) := by
    rw [hH]
    push_cast
    exact hh_succ_le_QQ_real n
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    rw [hH]
    push_cast
    have : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
    linarith
  -- `θ` and `1/θ ≤ Q³`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = c.eta * lamN c n := ⟨_, rfl⟩
  have hθe : θ = c.eta * c.lam / (H : ℝ) ^ 2 := by
    rw [hθ, hH]
    unfold lamN
    push_cast
    ring
  have hel : 0 < c.eta * c.lam := mul_pos hη hlam
  have hθ0 : 0 < θ := by
    rw [hθe]
    positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθe, div_le_one (by positivity)]
    have h1 : c.eta * c.lam ≤ 1 := by
      have h3 := mul_le_mul hη1 hlam1 hlam.le zero_le_one
      linarith
    have h2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ hH1
    linarith
  have hθinv : 1 / θ ≤ (QQ n : ℝ) ^ 3 := by
    have e : 1 / θ = 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 := by
      rw [hθe]
      field_simp
    rw [e]
    calc 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 2 :=
          mul_le_mul hA2 (pow_le_pow_left₀ (by linarith) hHQ 2) (by positivity) (by linarith)
      _ = (QQ n : ℝ) ^ 3 := by ring
  -- `ρ`
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 458 + 296 * H := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 2 * c.Cg * (QQ n : ℝ) ^ E / θ := ⟨_, rfl⟩
  have hD := fun j => DD_le c hCg n j
  rw [← hH, ← hE] at hD
  have hQE : (1 : ℝ) ≤ (QQ n : ℝ) ^ E := one_le_pow₀ hQ1
  have hρ : ∀ j, 1 + DD c n j / θ ≤ ρ := by
    intro j
    have h1 : DD c n j / θ ≤ c.Cg * (QQ n : ℝ) ^ E / θ :=
      div_le_div_of_nonneg_right (hD j).2 hθ0.le
    have h2 : 1 ≤ c.Cg * (QQ n : ℝ) ^ E / θ := by
      rw [le_div_iff₀ hθ0]
      have h3 := one_le_mul_of_one_le_of_one_le hCg hQE
      linarith
    rw [hρd]
    have e : 2 * c.Cg * (QQ n : ℝ) ^ E / θ =
        c.Cg * (QQ n : ℝ) ^ E / θ + c.Cg * (QQ n : ℝ) ^ E / θ := by ring
    rw [e]
    linarith
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).1.le hθ0.le
    linarith
  have hρle : ρ ≤ (QQ n : ℝ) ^ (E + 4) := by
    rw [hρd, div_eq_mul_one_div]
    calc 2 * c.Cg * (QQ n : ℝ) ^ E * (1 / θ) ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ E * (QQ n : ℝ) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA1 (by positivity)) hθinv
            (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ (E + 4) := by ring
  -- `ρ^i / θ ≤ n^{1/16}`
  have hiH : i + 1 ≤ H := by omega
  have hbig : ρ ^ i * (1 / θ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ρ ^ i * (1 / θ) ≤ ((QQ n : ℝ) ^ (E + 4)) ^ i * (QQ n : ℝ) ^ (E + 4) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hρle i)
            (hθinv.trans (pow_le_pow_right₀ hQ1 (by omega))) (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ ((E + 4) * (i + 1)) := by ring
      _ ≤ (QQ n : ℝ) ^ ((E + 4) * H) := pow_le_pow_right₀ hQ1 (Nat.mul_le_mul_left _ hiH)
      _ = (QQ n : ℝ) ^ (462 * H) * (QQ n : ℝ) ^ (296 * H ^ 2) := by
          rw [hE, ← pow_add]
          congr 1
          ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul hlin hsq (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 100 + 1 / 20) := (Real.rpow_add hn0 _ _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hb := beta_ge c n hθ hθ0 (fun j => (hD j).1) hρ i
  refine le_trans ?_ hb
  rw [Real.rpow_neg hn0.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : ρ ^ i * (1 / θ) * θ = ρ ^ i := by
    field_simp
  have h6 := mul_le_mul_of_nonneg_right hbig hθ0.le
  rw [h5] at h6
  linarith

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Gate.Cuts ====================

section

/-!
# The fixed cutoff functions of the gate (footnotes 2–5) and the sign of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1, footnotes 2–5 (pp. 24–25): the radial cutoff `χ`, the odd
truncation `phi`, the gate's radial cutoff `J` and the energy-error cutoff `g` are all built from
`ϱ(t) = e^{-1/t}` through the ratio `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`. This file records where they
vanish, where they equal one, and that they are smooth. It also records `τ > 0` and `β_i > 0`.
-/

open scoped ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

/-! ## The ratio `G(a, b)` -/

/-- `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`, the common form of the factors of `χ`, `J`, `g` and of the
integrand of `phi`. -/
noncomputable def G2 (a b : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho b)

lemma G2_nonneg (a b : ℝ) : 0 ≤ G2 a b :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_le_one (a b : ℝ) : G2 a b ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg b))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_of_nonpos {a : ℝ} (h : a ≤ 0) (b : ℝ) : G2 a b = 0 := by
  unfold G2
  rw [bumpRho_of_nonpos h, zero_div]

lemma G2_eq_one {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0) : G2 a b = 1 := by
  unfold G2
  rw [bumpRho_of_nonpos hb, add_zero, div_self (bumpRho_pos ha).ne']

lemma G2_den_pos {a b : ℝ} (h : 0 < a + b) : 0 < bumpRho a + bumpRho b := by
  by_cases ha : 0 < a
  · exact add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg b)
  · exact add_pos_of_nonneg_of_pos (bumpRho_nonneg a) (bumpRho_pos (by linarith [not_lt.1 ha]))

lemma contDiffAt_G2 {f g : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ ∞ f r) (hg : ContDiffAt ℝ ∞ g r)
    (h : 0 < f r + g r) : ContDiffAt ℝ ∞ (fun s => G2 (f s) (g s)) r := by
  have hf' : ContDiffAt ℝ ∞ (fun s => bumpRho (f s)) r := contDiff_bumpRho.contDiffAt.comp r hf
  have hg' : ContDiffAt ℝ ∞ (fun s => bumpRho (g s)) r := contDiff_bumpRho.contDiffAt.comp r hg
  exact hf'.div (hf'.add hg') (G2_den_pos h).ne'

lemma contDiff_G2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ r, 0 < f r + g r) : ContDiff ℝ ∞ fun s => G2 (f s) (g s) :=
  contDiff_iff_contDiffAt.2 fun r => contDiffAt_G2 hf.contDiffAt hg.contDiffAt (h r)

/-! ## The gate's radial cutoff `J` and the cutoff `χ` -/

lemma Jcut_eq (r : ℝ) : Jcut r = G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl

lemma Jcut_nonneg (r : ℝ) : 0 ≤ Jcut r := by
  rw [Jcut_eq]
  exact mul_nonneg (G2_nonneg _ _) (G2_nonneg _ _)

lemma Jcut_le_one (r : ℝ) : Jcut r ≤ 1 := by
  rw [Jcut_eq]
  exact mul_le_one₀ (G2_le_one _ _) (G2_nonneg _ _) (G2_le_one _ _)

lemma Jcut_of_le {r : ℝ} (h : r ≤ 0.725) : Jcut r = 0 := by
  rw [Jcut_eq, G2_of_nonpos (by linarith), zero_mul]

/-- `J` is supported in `(0.725, 0.925)`. -/
lemma Jcut_ne_zero_imp {r : ℝ} (h : Jcut r ≠ 0) : 0.725 < r ∧ r < 0.925 := by
  rw [Jcut_eq] at h
  constructor
  · by_contra hc
    exact h (by rw [G2_of_nonpos (by linarith [not_lt.1 hc]), zero_mul])
  · by_contra hc
    exact h (by rw [G2_of_nonpos (a := 0.925 - r) (by linarith [not_lt.1 hc]), mul_zero])

lemma contDiff_Jcut : ContDiff ℝ ∞ Jcut := by
  have h : Jcut = fun r => G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl
  rw [h]
  exact (contDiff_G2 (f := fun r : ℝ => r - 0.725) (g := fun r : ℝ => 0.75 - r)
      (contDiff_id.sub contDiff_const) (contDiff_const.sub contDiff_id)
      (fun r => by show (0 : ℝ) < r - 0.725 + (0.75 - r); linarith)).mul
    (contDiff_G2 (f := fun r : ℝ => 0.925 - r) (g := fun r : ℝ => r - 0.9)
      (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
      (fun r => by show (0 : ℝ) < 0.925 - r + (r - 0.9); linarith))

/-- `χ = 1` on `[0.7, 0.95]`. -/
lemma chiCut_eq_one {r : ℝ} (h1 : 0.7 ≤ r) (h2 : r ≤ 0.95) : chiCut r = 1 := by
  unfold chiCut
  rw [bumpRho_of_nonpos (by linarith : (0.7 : ℝ) - r ≤ 0),
    bumpRho_of_nonpos (by linarith : r - (0.95 : ℝ) ≤ 0), add_zero, add_zero,
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < r - 0.65)).ne',
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < 1 - r)).ne', mul_one]

/-! ## The energy-error cutoff `g` -/

lemma gCut_eq (t : ℝ) : gCut t = G2 (1 - t) (t - 1 / 2) := rfl

lemma gCut_nonneg (t : ℝ) : 0 ≤ gCut t := G2_nonneg _ _

lemma gCut_le_one (t : ℝ) : gCut t ≤ 1 := G2_le_one _ _

/-- `g` vanishes on `[1, ∞)`. -/
lemma lt_one_of_gCut_ne_zero {t : ℝ} (h : gCut t ≠ 0) : t < 1 := by
  by_contra hc
  exact h (G2_of_nonpos (by linarith [not_lt.1 hc]) _)

/-- `g = 1` on `(-∞, 1/2]`. -/
lemma gCut_eq_one {t : ℝ} (h : t ≤ 1 / 2) : gCut t = 1 :=
  G2_eq_one (by linarith) (by linarith)

lemma contDiff_gCut : ContDiff ℝ ∞ gCut := by
  have h : gCut = fun t => G2 (1 - t) (t - 1 / 2) := rfl
  rw [h]
  exact contDiff_G2 (f := fun t : ℝ => 1 - t) (g := fun t : ℝ => t - 1 / 2)
    (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
    (fun t => by show (0 : ℝ) < 1 - t + (t - 1 / 2); linarith)

/-! ## The truncation `phi` and the energy truncation `U_i` -/

/-- The integrand of `phi`. -/
noncomputable def phiD (s : ℝ) : ℝ := G2 (2 - |s|) (|s| - 1)

lemma contDiff_phiD : ContDiff ℝ ∞ phiD := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : |s| < 1
  · have hev : phiD =ᶠ[nhds s] fun _ => 1 := by
      have hopen : IsOpen {u : ℝ | |u| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hs] with u hu
      have hu' : |u| < 1 := hu
      exact G2_eq_one (by linarith) (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs (by simp)
    have habs : ContDiffAt ℝ ∞ (fun u : ℝ => |u|) s := contDiffAt_abs hs0
    exact contDiffAt_G2 (f := fun u : ℝ => 2 - |u|) (g := fun u : ℝ => |u| - 1)
      (contDiffAt_const.sub habs) (habs.sub contDiffAt_const)
      (by show (0 : ℝ) < 2 - |s| + (|s| - 1); linarith)

lemma hasDerivAt_phiTrunc (t : ℝ) : HasDerivAt phiTrunc (phiD t) t := by
  have hc : Continuous phiD := contDiff_phiD.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `phi` is smooth. -/
lemma contDiff_phiTrunc : ContDiff ℝ ∞ phiTrunc := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_phiTrunc t).differentiableAt, ?_⟩
  have hd : deriv phiTrunc = phiD := funext fun t => (hasDerivAt_phiTrunc t).deriv
  rw [hd]
  exact contDiff_phiD

/-- `U_i` is smooth. -/
lemma contDiff_Ucut (c : Consts) (n i : ℕ) : ContDiff ℝ ∞ (Ucut c n i) := by
  have h : Ucut c n i = fun s : ℝ => (n : ℝ) * beta c n i ^ 2 / lamN c n *
      phiTrunc (lamN c n * s / ((n : ℝ) * beta c n i)) := rfl
  rw [h]
  exact contDiff_const.mul (contDiff_phiTrunc.comp ((contDiff_const.mul contDiff_id).div_const _))

/-! ## The sign of the parameters -/

lemma one_le_PP (n : ℕ) : (1 : ℝ) ≤ (PP n : ℝ) := by
  have h : 1 ≤ QQ n ^ 64 := Nat.one_le_pow _ _ (QQ_pos n)
  exact_mod_cast h

lemma tau_pos (n : ℕ) : 0 < tau n := by
  unfold tau
  have h : 0 < Real.log (2 * PP n) := Real.log_pos (by linarith [one_le_PP n])
  positivity

/-- `β_i > 0`. -/
lemma beta_pos (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hlam : 0 < c.lam) (n i : ℕ) :
    0 < beta c n i := by
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη (div_pos hlam (by positivity))
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  have hρ : ∀ j, 1 + DD c n j / (c.eta * lamN c n) ≤
      1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := fun j => by
    have h1 := div_le_div_of_nonneg_right (DD_le c hCg n j).2 hθ0.le
    linarith
  have hρ0 : 0 < 1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := by
    have h1 := hρ 0
    have h2 := div_pos (hD 0) hθ0
    linarith
  exact lt_of_lt_of_le (div_pos hθ0 (pow_pos hρ0 i)) (beta_ge c n rfl hθ0 hD hρ i)

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Degs ====================

section

/-!
# The degree set and the amplitudes `a_{i,p}`

Zhou, Suzuki, arXiv:2611.05813, (14) and (61) (pp. 24, 56): the degree set `{4, 6, …, P}` is
nonempty, its elements lie in `[4, P]`, and `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

lemma four_mem_degs (n : ℕ) : 4 ∈ degs n := by
  unfold degs
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, le_refl 4, ⟨2, rfl⟩⟩
  have h : 2 ^ 64 ≤ PP n := by
    unfold PP
    exact Nat.pow_le_pow_left (two_le_QQ n) 64
  have h4 : (4 : ℕ) ≤ 2 ^ 64 := by norm_num
  omega

instance degNonempty (n : ℕ) : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩

lemma deg_bounds {n : ℕ} (p : Deg n) : 4 ≤ p.1 ∧ p.1 ≤ PP n := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.2.1, by omega⟩

/-- `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aa_ge (n : ℕ) (i : Lvl n) (p : Deg n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aa n i p := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - i + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  have hScast : (S n i : ℝ) = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := by
    unfold S
    rw [hm]
    push_cast
    rfl
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hScast] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  obtain ⟨hp4, hpP⟩ := deg_bounds p
  have hp0 : (0 : ℝ) < (p.1 : ℝ) := by
    have : (4 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp4
    linarith
  have hpQ : (p.1 : ℝ) ≤ (QQ n : ℝ) ^ 64 := by
    rw [← PP_cast]
    exact_mod_cast hpP
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  have hY1 : (1 : ℝ) ≤ (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := one_le_pow₀ hQ1
  have hprod : (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    calc (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)
        ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) :=
          mul_le_mul hmQ hL hL0.le (by linarith)
      _ = (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by ring
  have hsq0 : 0 < Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) hL0)
  have hsq : Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hS0 : (0 : ℝ) < (S n i : ℝ) := by linarith
  unfold aa
  rw [← hm]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (p.1 : ℝ) ^ 4 * (S n i : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i))
      ≤ ((QQ n : ℝ) ^ 64) ^ 4 * ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 2 *
          (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
        gcongr
    _ = (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) := by ring

/-- `min_p a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aMin_ge (n : ℕ) (i : Lvl n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aMin n i :=
  le_ciInf fun p => aa_ge n i p

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Gate.Smooth ====================

section

/-!
# Smoothness of the gates and of the prefix potentials (Lemma 4.1)

Zhou, Suzuki, arXiv:2611.05813, §4.1, Lemma 4.1 (p. 25): the gates `G_i`, the gate products `A_i`
and the potentials `V_i` are smooth. Here they are shown to be smooth jointly in the coefficient
vector and the point, which gives at once the smoothness in the point for fixed coefficients and
the Borel measurability of the gradient as a function of both.

The radial factors `J(‖x_j‖/√n)` are smooth because `J` vanishes near `0`; the logarithm in the
gate is applied to a sum of hyperbolic cosines, which is positive.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Radial functions of one block -/

/-- A function vanishing on `(-∞, r₀]`, `r₀ > 0`, composed with `x ↦ ‖x_l‖/√n` vanishes near a
point whose block `l` is zero. -/
lemma eventually_radial_eq_zero {f : ℝ → ℝ} {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, f (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact h0 0 hr0.le
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (r0 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine h0 _ ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => f (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_radial_eq_zero hr0 h0 h)
  · exact hf.contDiffAt.comp x ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-! ## Fields and energies, jointly in `(Ξ, x)` -/

lemma contDiff_fieldp_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2) =
      fun z => ⟪z.1, feat j p z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_feat j p).comp contDiff_snd)

lemma contDiff_field_joint (j : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => field z.1 j z.2 := by
  have h : (fun z : Coef n × Point (dn n) => field z.1 j z.2) =
      fun z => ⟪z.1, featLevel j z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_featLevel j).comp contDiff_snd)

lemma contDiff_energy_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => energy z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => energy z.1 j p z.2) =
      fun z => fieldp z.1 j p z.2 / ((n : ℝ) * aa n j p ^ 2) := rfl
  rw [h]
  exact (contDiff_fieldp_joint j p).div_const _

/-! ## The gate -/

/-- The sum inside the logarithm of the gate (19). -/
noncomputable def coshSum (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) : ℝ :=
  ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) * (energy Ξ i p x + beta c n i))

lemma coshSum_pos (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 < coshSum c Ξ i x := by
  have hne : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩
  exact Finset.sum_pos (fun p _ => mul_pos two_pos (Real.cosh_pos _)) Finset.univ_nonempty

lemma gate_eq (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gate c Ξ i x =
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk x j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c Ξ i x)) := rfl

lemma gate_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gate c Ξ i x := by
  rw [gate_eq]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Jcut_nonneg _) (gCut_nonneg _)

lemma gateProd_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gateProd c Ξ i x :=
  Finset.prod_nonneg fun _ _ => gate_nonneg c Ξ _ x

lemma contDiff_coshSum_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2) = fun z =>
      ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) *
        (energy z.1 i p z.2 + beta c n i)) := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_const.mul
    ((contDiff_const.mul ((contDiff_energy_joint i p).add contDiff_const)).cosh)

/-- The gate is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gate_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gate c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gate c z.1 i z.2) = fun z =>
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk z.2 j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c z.1 i z.2)) := rfl
  rw [h]
  have hJ : ∀ j : Lvl n, ContDiff ℝ ∞ fun z : Coef n × Point (dn n) =>
      Jcut (‖blk z.2 j‖ / Real.sqrt n) := fun j =>
    (contDiff_radial contDiff_Jcut (r0 := 0.725) (by norm_num)
      (fun r hr => Jcut_of_le hr) j).comp contDiff_snd
  have hlog : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Real.log (coshSum c z.1 i z.2) :=
    (contDiff_coshSum_joint c i).log fun z => (coshSum_pos c z.1 i z.2).ne'
  exact (contDiff_prod fun j _ => hJ j).mul (contDiff_gCut.comp (contDiff_const.mul hlog))

/-- The gate product is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gateProd_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2) = fun z =>
      ∏ j ∈ Finset.univ.filter (fun j : Lvl n => j < i), gate c z.1 j z.2 := rfl
  rw [h]
  exact contDiff_prod fun j _ => contDiff_gate_joint c j

/-- The prefix potentials are smooth, jointly in the coefficients and the point. -/
theorem contDiff_Vpre_joint (c : Consts) (k : ℕ) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2 := by
  have h : (fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2) = fun z =>
      3 / 4 * ‖z.2‖ ^ 2 + ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < k),
        gateProd c z.1 j z.2 * Ucut c n j (field z.1 j z.2) := rfl
  rw [h]
  have hB : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => ‖z.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  exact (contDiff_const.mul hB).add (ContDiff.sum fun j _ =>
    (contDiff_gateProd_joint c j).mul ((contDiff_Ucut c n j).comp (contDiff_field_joint j)))

/-! ## Smoothness in the point -/

theorem contDiff_gate (c : Consts) (Ξ : Coef n) (i : Lvl n) : ContDiff ℝ ∞ (gate c Ξ i) := by
  have h := (contDiff_gate_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

theorem contDiff_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    ContDiff ℝ ∞ (gateProd c Ξ i) := by
  have h := (contDiff_gateProd_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

/-- **Lemma 4.1.** The prefix potentials are smooth. -/
theorem contDiff_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : ContDiff ℝ ∞ (Vpre c Ξ k) := by
  have h := (contDiff_Vpre_joint c k).comp (contDiff_prodMk_right Ξ)
  exact h

lemma differentiable_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Differentiable ℝ (gateProd c Ξ i) :=
  (contDiff_gateProd c Ξ i).differentiable (by simp)

lemma differentiable_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : Differentiable ℝ (Vpre c Ξ k) :=
  (contDiff_Vpre c Ξ k).differentiable (by simp)

/-! ## Measurability of the gradients -/

/-- The gradient in the point of a jointly continuous function is a Borel function of the
parameter and the point. -/
lemma measurable_gradient_param {f : Coef n → Point (dn n) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Measurable fun z : Coef n × Point (dn n) => gradient (f z.1) z.2 := by
  have h1 : Measurable fun z : Coef n × Point (dn n) => fderiv ℝ (f z.1) z.2 :=
    measurable_fderiv_with_param ℝ hf
  have h2 : Measurable fun L : Point (dn n) →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (Point (dn n))).symm L :=
    (InnerProductSpace.toDual ℝ (Point (dn n))).symm.continuous.measurable
  have h3 := h2.comp h1
  exact h3

lemma measurable_gradient_Vpre (c : Consts) (k : ℕ) :
    Measurable fun z : Coef n × Point (dn n) => gradient (Vpre c z.1 k) z.2 :=
  measurable_gradient_param (f := fun Ξ => Vpre c Ξ k) (contDiff_Vpre_joint c k).continuous

lemma measurable_gradient_gateProd (c : Consts) (i : Lvl n) :
    Measurable fun z : Coef n × Point (dn n) => gradient (gateProd c z.1 i) z.2 :=
  measurable_gradient_param (f := fun Ξ => gateProd c Ξ i) (contDiff_gateProd_joint c i).continuous

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Gate.Prefix ====================

section

/-!
# The step from `V_{i-1}` to `V_i`, and the dependence on the coefficients of lower levels

Zhou, Suzuki, arXiv:2611.05813, §4.1 and Lemma 4.5 (p. 32): `V_i = V_{i-1} + A_i U_i(H_i)`, hence
`grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`; the gate product `A_i` is
nonnegative, so its gradient vanishes at its zeros; and `A_i`, `V_{i-1}` depend on the coefficient
vector only through its blocks of levels `< i`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Dependence on the coefficients -/

lemma fieldp_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : fieldp Ξ j p x = fieldp Ξ' j p x := by
  unfold fieldp
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.1 = (j, p)
  · rw [h k (by rw [hk])]
  · have h0 : feat j p x k = 0 := by
      show (if k.1 = (j, p) then _ else _) = _
      rw [if_neg hk]
    rw [h0, mul_zero, mul_zero]

lemma field_eq_sum (Ξ : Coef n) (j : Lvl n) (x : Point (dn n)) :
    field Ξ j x = ∑ p : Deg n, fieldp Ξ j p x := by
  unfold field fieldp featLevel
  rw [inner_sum]

lemma field_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (x : Point (dn n)) : field Ξ j x = field Ξ' j x := by
  rw [field_eq_sum, field_eq_sum]
  exact Finset.sum_congr rfl fun p _ => fieldp_congr h p x

lemma energy_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : energy Ξ j p x = energy Ξ' j p x := by
  unfold energy
  rw [fieldp_congr h p x]

/-- The gate of level `j` depends only on the coefficients of level `j`. -/
lemma gate_congr (c : Consts) {Ξ Ξ' : Coef n} {j : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k) : gate c Ξ j = gate c Ξ' j := by
  funext x
  rw [gate_eq, gate_eq]
  have e : coshSum c Ξ j x = coshSum c Ξ' j x := by
    unfold coshSum
    exact Finset.sum_congr rfl fun p _ => by rw [energy_congr h p x]
  rw [e]

/-- `A_i` depends only on the coefficients of levels `< i`. -/
lemma gateProd_congr (c : Consts) {Ξ Ξ' : Coef n} {i : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) : gateProd c Ξ i = gateProd c Ξ' i := by
  funext x
  unfold gateProd
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j < i := (Finset.mem_filter.1 hj).2
  rw [gate_congr c (fun k hk => h k (by rw [hk]; exact hji))]

/-- `Vpre c Ξ m` depends only on the coefficients of levels `< m`. -/
lemma Vpre_congr (c : Consts) {Ξ Ξ' : Coef n} {m : ℕ}
    (h : ∀ k : CIdx n, (k.1.1 : ℕ) < m → Ξ k = Ξ' k) : Vpre c Ξ m = Vpre c Ξ' m := by
  funext x
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ j x * Ucut c n j (field Ξ j x) =
      ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ' j x * Ucut c n j (field Ξ' j x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : (j : ℕ) < m := (Finset.mem_filter.1 hj).2
    have hA : gateProd c Ξ j = gateProd c Ξ' j :=
      gateProd_congr (i := j) c fun k hk => h k (lt_trans (Fin.lt_def.1 hk) hjm)
    have hF : field Ξ j x = field Ξ' j x :=
      field_congr (j := j) (fun k hk => h k (by rw [hk]; exact hjm)) x
    rw [hA, hF]
  show Bq x + _ = Bq x + _
  rw [hsum]

/-! ## One step of the potential -/

/-- `V_i = V_{i-1} + A_i U_i(H_i)`. -/
lemma Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Vpre c Ξ (i + 1) =
      fun x => Vpre c Ξ i x + gateProd c Ξ i x * Ucut c n i (field Ξ i x) := by
  funext x
  unfold Vpre
  have hs : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (Fin.ext h1)
    · rintro (h1 | h1)
      · rw [h1]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h1
  have hni : i ∉ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ)) := by
    rw [Finset.mem_filter]
    exact fun h => lt_irrefl _ h.2
  rw [hs, Finset.sum_insert hni]
  ring

lemma inner_gradient {d : ℕ} (f : Point d → ℝ) (x v : Point d) :
    ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma differentiable_Ucut (c : Consts) (n i : ℕ) : Differentiable ℝ (Ucut c n i) :=
  (contDiff_Ucut c n i).differentiable (by simp)

/-- `grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`, at every point. -/
theorem gradient_Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gradient (Vpre c Ξ (i + 1)) x = gradient (Vpre c Ξ i) x +
      (Ucut c n i (field Ξ i x) • gradient (gateProd c Ξ i) x +
        (gateProd c Ξ i x * deriv (Ucut c n i) (field Ξ i x)) • gradient (field Ξ i) x) := by
  have hV : HasFDerivAt (Vpre c Ξ i) (fderiv ℝ (Vpre c Ξ i) x) x :=
    (differentiable_Vpre c Ξ i x).hasFDerivAt
  have hA : HasFDerivAt (gateProd c Ξ i) (fderiv ℝ (gateProd c Ξ i) x) x :=
    (differentiable_gateProd c Ξ i x).hasFDerivAt
  have hH : HasFDerivAt (field Ξ i) (fderiv ℝ (field Ξ i) x) x :=
    (differentiable_field Ξ i x).hasFDerivAt
  have hU : HasDerivAt (Ucut c n i) (deriv (Ucut c n i) (field Ξ i x)) (field Ξ i x) :=
    (differentiable_Ucut c n i _).hasDerivAt
  have hUH : HasFDerivAt (fun y => Ucut c n i (field Ξ i y))
      (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) x :=
    hU.comp_hasFDerivAt x hH
  have hsum := hV.add (hA.mul hUH)
  have e : fderiv ℝ (Vpre c Ξ (i + 1)) x = fderiv ℝ (Vpre c Ξ i) x +
      (gateProd c Ξ i x • (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) +
        Ucut c n i (field Ξ i x) • fderiv ℝ (gateProd c Ξ i) x) := by
    rw [Vpre_succ]
    exact hsum.fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient, inner_gradient, inner_gradient, e]
  show fderiv ℝ (Vpre c Ξ i) x v +
    (gateProd c Ξ i x * (deriv (Ucut c n i) (field Ξ i x) * fderiv ℝ (field Ξ i) x v) +
      Ucut c n i (field Ξ i x) * fderiv ℝ (gateProd c Ξ i) x v) = _
  ring

/-- The gradient of the gate product vanishes at its zeros (it is nonnegative). -/
theorem gradient_gateProd_eq_zero (c : Consts) (Ξ : Coef n) (i : Lvl n) {x : Point (dn n)}
    (h : gateProd c Ξ i x = 0) : gradient (gateProd c Ξ i) x = 0 := by
  have hmin : IsLocalMin (gateProd c Ξ i) x := by
    show ∀ᶠ y in nhds x, gateProd c Ξ i x ≤ gateProd c Ξ i y
    refine Filter.Eventually.of_forall fun y => ?_
    rw [h]
    exact gateProd_nonneg c Ξ i y
  unfold gradient
  rw [hmin.fderiv_eq_zero, map_zero]

/-- `H_{i,p}(x) = C_i(x) F_{i,p}(x_i/‖x_i‖, …)`. -/
lemma fieldp_eq_Ccut_mul (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    fieldp Ξ i p x = Ccut i x * angF Ξ i p (dir x) := by
  have hR : Ccut i x * angF Ξ i p (dir x) =
      ∑ ι : Fin (p.1 * S n i) → Fin n, Ξ ⟨(i, p), ι⟩ *
        (Real.sqrt n * aa n i p * Ccut i x * tensorPow i p.1 (dir x) ι) := by
    unfold angF
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ι _ => by ring
  rw [hR]
  unfold fieldp
  rw [inner_eq_sum, Fintype.sum_sigma, Finset.sum_eq_single (i, p)]
  · refine Finset.sum_congr rfl fun ι _ => ?_
    show Ξ ⟨(i, p), ι⟩ * (if (i, p) = (i, p) then
      Real.sqrt n * aa n i p * Ccut i x * tensorPow i p.1 (dir x) ι else 0) = _
    rw [if_pos rfl]
  · intro b _ hb
    refine Finset.sum_eq_zero fun ι _ => ?_
    show Ξ ⟨b, ι⟩ * (if b = (i, p) then
      Real.sqrt n * aa n b.1 b.2 * Ccut b.1 x * tensorPow b.1 b.2.1 (dir x) ι else 0) = 0
    rw [if_neg hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Warm.Even ====================

section

/-!
# The potentials are even (Lemma 4.1 (2))

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.1 (2) (p. 25): `V_i(−x) = V_i(x)`. The norms of the blocks
do not change under `x ↦ −x`, the directions change sign, and `ψ_i^{⊗p}` has `p S_i` slots with
`p` even.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate OAI.LogConcaveSampling

variable {n : ℕ}

lemma blk_neg (x : Point (dn n)) (j : Lvl n) : blk (-x) j = -blk x j := by
  ext a
  rfl

lemma dir_neg (x : Point (dn n)) (j : Lvl n) : dir (-x) j = -dir x j := by
  unfold dir
  rw [blk_neg, norm_neg, smul_neg]

lemma Ccut_neg (i : Lvl n) (x : Point (dn n)) : Ccut i (-x) = Ccut i x := by
  unfold Ccut
  exact Finset.prod_congr rfl fun l _ => by rw [blk_neg, norm_neg]

lemma even_deg (p : Deg n) : Even p.1 := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter] at h
  exact h.2.2

lemma extendDirs_neg (u : Lvl n → Point n) (k : ℕ) (c : Fin n) :
    extendDirs (fun j => -u j) k c = -extendDirs u k c := by
  unfold extendDirs
  by_cases h : k < hh n + 1
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h]
    simp

lemma tensorPow_neg (i : Lvl n) (p : Deg n) (u : Lvl n → Point n)
    (ι : Fin (p.1 * S n i) → Fin n) :
    tensorPow i p.1 (fun j => -u j) ι = tensorPow i p.1 u ι := by
  unfold tensorPow
  simp only [extendDirs_neg]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    Even.neg_one_pow ((even_deg p).mul_right _), one_mul]

lemma angF_neg (Ξ : Coef n) (i : Lvl n) (p : Deg n) (u : Lvl n → Point n) :
    angF Ξ i p (fun j => -u j) = angF Ξ i p u := by
  unfold angF
  simp only [tensorPow_neg]

lemma fieldp_neg (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    fieldp Ξ i p (-x) = fieldp Ξ i p x := by
  have hd : dir (-x) = fun j => -dir x j := funext fun j => dir_neg x j
  rw [fieldp_eq_Ccut_mul, fieldp_eq_Ccut_mul, Ccut_neg, hd, angF_neg]

lemma field_neg (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) : field Ξ i (-x) = field Ξ i x := by
  rw [field_eq_sum, field_eq_sum]
  exact Finset.sum_congr rfl fun p _ => fieldp_neg Ξ i p x

lemma energy_neg (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    energy Ξ i p (-x) = energy Ξ i p x := by
  unfold energy
  rw [fieldp_neg]

lemma gate_neg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gate c Ξ i (-x) = gate c Ξ i x := by
  rw [gate_eq, gate_eq]
  have h1 : coshSum c Ξ i (-x) = coshSum c Ξ i x := by
    unfold coshSum
    exact Finset.sum_congr rfl fun p _ => by rw [energy_neg]
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j),
        Jcut (‖blk (-x) j‖ / Real.sqrt n)) =
      ∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk x j‖ / Real.sqrt n) :=
    Finset.prod_congr rfl fun j _ => by rw [blk_neg, norm_neg]
  rw [h1, h2]

lemma gateProd_neg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gateProd c Ξ i (-x) = gateProd c Ξ i x := by
  unfold gateProd
  exact Finset.prod_congr rfl fun j _ => gate_neg c Ξ j x

/-- **Lemma 4.1 (2).** The prefix potentials are even. -/
theorem Vpre_neg (c : Consts) (Ξ : Coef n) (m : ℕ) (x : Point (dn n)) :
    Vpre c Ξ m (-x) = Vpre c Ξ m x := by
  have hs : ∀ j : Lvl n, gateProd c Ξ j (-x) * Ucut c n j (field Ξ j (-x)) =
      gateProd c Ξ j x * Ucut c n j (field Ξ j x) := fun j => by
    rw [gateProd_neg, field_neg]
  unfold Vpre Bq
  rw [norm_neg]
  simp only [hs]

end SampQueryLB.Dev.Warm

end

-- ==================== P2M.SampQueryLB.Warm.Embed ====================

section

/-!
# The embedding of one block

`embBlk j w` is the point of `ℝ^{d_n}` whose block `j` is `w` and whose other blocks vanish, so
that `⟨embBlk j w, x⟩ = ⟨w, x_j⟩` and `‖embBlk j w‖ = ‖w‖`. With `j = h` this turns the slab
coordinate `v^⊤ x_h` of Zhou, Suzuki, arXiv:2611.05813, §7.1, into `⟨u, x⟩` with a unit vector `u`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-- The point with block `j` equal to `w` and the other blocks zero. -/
noncomputable def embBlk (j : Lvl n) (w : Point n) : Point (dn n) :=
  WithLp.toLp 2 fun k : Fin (dn n) =>
    if ((finProdFinEquiv (m := hh n + 1) (n := n)).symm k).1 = j then
      w ((finProdFinEquiv (m := hh n + 1) (n := n)).symm k).2 else 0

lemma embBlk_apply (j : Lvl n) (w : Point n) (q : Lvl n × Fin n) :
    embBlk j w (finProdFinEquiv q) = if q.1 = j then w q.2 else 0 := by
  show (if ((finProdFinEquiv (m := hh n + 1) (n := n)).symm (finProdFinEquiv q)).1 = j then
    w ((finProdFinEquiv (m := hh n + 1) (n := n)).symm (finProdFinEquiv q)).2 else 0) = _
  rw [Equiv.symm_apply_apply]

lemma inner_embBlk (j : Lvl n) (w : Point n) (x : Point (dn n)) :
    ⟪embBlk j w, x⟫ = ⟪w, blk x j⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  have h2 : ∑ k : Fin (dn n), embBlk j w k * x k =
      ∑ q : Lvl n × Fin n, (if q.1 = j then w q.2 else 0) * x (finProdFinEquiv q) := by
    refine (Fintype.sum_equiv (finProdFinEquiv (m := hh n + 1) (n := n)) _ _ fun q => ?_).symm
    show _ = embBlk j w (finProdFinEquiv q) * x (finProdFinEquiv q)
    rw [embBlk_apply]
  rw [h2, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_pos rfl]
    rfl
  · intro l _ hl
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg hl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma blk_embBlk (j : Lvl n) (w : Point n) : blk (embBlk j w) j = w := by
  ext a
  show embBlk j w (finProdFinEquiv (j, a)) = w a
  rw [embBlk_apply, if_pos rfl]

lemma norm_embBlk (j : Lvl n) (w : Point n) : ‖embBlk j w‖ = ‖w‖ := by
  have h : ‖embBlk j w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_embBlk, blk_embBlk, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end SampQueryLB.Dev.Warm

end

-- ==================== P2M.SampQueryLB.Lemma71 ====================

section

/-!
# Lemma 7.1: properties of the warm initialization

Zhou, Suzuki, arXiv:2611.05813, Lemma 7.1 (p. 57), proof in §7.2 (pp. 59–61).

For an admissible `Ξ` the hard potential `V = V^Ξ_h` is smooth, even, and satisfies
`I <= Hess V <= 2 I` (Proposition 4.2 (2), imported). The slab coordinate `v^⊤ x_h` is `⟨u, x⟩` for the
unit vector `u` with last block `v`, so the statement follows from the results of `Warm/Init.lean`
and `Warm/PL.lean` for a general even potential with these Hessian bounds.
-/

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Warm SampQueryLB.Dev.Prop42

/-- `ForChosenConstants` is monotone, with the standing bounds on the constants available. -/
lemma forChosenConstants_mono {P Q : Consts → Prop}
    (h : ∀ c : Consts, 0 < c.Cf → 1 ≤ c.Cg → 0 < c.eta → c.eta ≤ 1 → 0 < c.lam →
      c.lam ≤ 1 / 2 → P c → Q c)
    (hP : ForChosenConstants P) : ForChosenConstants Q := by
  obtain ⟨Cf0, hCf⟩ := hP
  refine ⟨Cf0, fun Cf hCf0 hCf1 => ?_⟩
  obtain ⟨Cg0, hCg⟩ := hCf Cf hCf0 hCf1
  refine ⟨Cg0, fun Cg hCg1 hCg0 => ?_⟩
  obtain ⟨eta0, heta0, lam0, hlam0, hall⟩ := hCg Cg hCg1 hCg0
  refine ⟨eta0, heta0, lam0, hlam0, fun eta lam h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  exact h ⟨Cf, Cg, eta, lam⟩ hCf0 hCg1 h1 h2 h4 h5 (hall eta lam h1 h2 h3 h4 h5 h6 h7)

variable {n : ℕ}

/-- **Lemma 7.1** for one admissible coefficient vector, given the Hessian bounds. -/
theorem lemma_7_1_core (c : Consts) {ϑ : ℝ → ℝ} (hϑ : IsSlabProfile ϑ) (Ξ : Coef n)
    (hH : HessianBetween (Vhard c Ξ) 1 2) (v : Point n) (hv : ‖v‖ = 1) :
    IsProbabilityMeasure (nuInit c ϑ Ξ v) ∧
      HasSmoothPosEvenDensity (nuInit c ϑ Ξ v) ∧
      MeanZero (nuInit c ϑ Ξ v) ∧
      ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ Zinit c ϑ Ξ v ∧ Zinit c ϑ Ξ v ≤ 1 ∧
      RatioBounds (nuInit c ϑ Ξ v) (piHard c Ξ) 3 100 ∧
      0.206 < 2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi) ∧
      nuInit c ϑ Ξ v {x | |slabCoord v x| ≤ 9 / 20} ≤ ENNReal.ofReal (3 / 100) ∧
      ENNReal.ofReal (2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi)) ≤
        piHard c Ξ {x | |slabCoord v x| ≤ 7 / 25} := by
  obtain ⟨V, hVdef⟩ : ∃ V : Point (dn n) → ℝ, V = Vhard c Ξ := ⟨_, rfl⟩
  have hVinf : ContDiff ℝ (⊤ : ℕ∞) V := by
    rw [hVdef]
    exact Gate.contDiff_Vpre c Ξ (hh n + 1)
  have hV2 : ContDiff ℝ 2 V := contDiff_two_of_infty hVinf
  have heven : ∀ x, V (-x) = V x := by
    rw [hVdef]
    exact Vpre_neg c Ξ (hh n + 1)
  rw [← hVdef] at hH
  have hprob := isProbabilityMeasure_gibbs hV2 heven hH
  obtain ⟨u, hudef⟩ : ∃ u : Point (dn n), u = embBlk (lastLvl n) v := ⟨_, rfl⟩
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_embBlk, hv]
  have hslab : ∀ x : Point (dn n), slabCoord v x = ⟪u, x⟫ := fun x => by
    rw [hudef, inner_embBlk]
    rfl
  have hπ : piHard c Ξ = gibbs V := by
    rw [hVdef]
    rfl
  have hZ : Zinit c ϑ Ξ v = ZU V ϑ u := by
    unfold Zinit ZU gU
    rw [hπ]
    simp only [hslab]
  have hν : nuInit c ϑ Ξ v = nuU V ϑ u := by
    have hg : (fun x : Point (dn n) => ENNReal.ofReal (fInit ϑ (slabCoord v x))) = gU ϑ u := by
      funext x
      rw [hslab]
      rfl
    unfold nuInit nuU
    rw [hZ, hπ, hg]
  have hS1 : {x : Point (dn n) | |slabCoord v x| ≤ 9 / 20} = {x | |⟪u, x⟫| ≤ 9 / 20} := by
    ext x
    simp only [Set.mem_setOf_eq, hslab]
  have hS2 : {x : Point (dn n) | |slabCoord v x| ≤ 7 / 25} = {x | |⟪u, x⟫| ≤ 7 / 25} := by
    ext x
    simp only [Set.mem_setOf_eq, hslab]
  rw [hν, hZ, hπ, hS1, hS2]
  exact ⟨isProbabilityMeasure_nuU hV2 heven hH hprob hϑ hu,
    hasSmoothPosEvenDensity_nuU hVinf heven hH hprob hϑ hu,
    meanZero_nuU hV2 heven hH hprob hϑ hu,
    ZU_ge hV2 heven hH hprob hϑ hu, ZU_le_one hϑ hprob u,
    ratioBounds_nuU hV2 heven hH hprob hϑ hu, slab_const_gt,
    nuU_slab_le hV2 heven hH hprob hϑ hu, gibbs_cslab_ge hV2 heven hH hprob hu⟩

/-- **Lemma 7.1.** -/
theorem lemma_7_1_main :
    ∀ ϑ : ℝ → ℝ, IsSlabProfile ϑ →
      ForChosenConstants fun c => ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∀ Ξ ∈ Eadm c n, ∀ v : Point n, ‖v‖ = 1 →
          IsProbabilityMeasure (nuInit c ϑ Ξ v) ∧
          HasSmoothPosEvenDensity (nuInit c ϑ Ξ v) ∧
          MeanZero (nuInit c ϑ Ξ v) ∧
          ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ Zinit c ϑ Ξ v ∧ Zinit c ϑ Ξ v ≤ 1 ∧
          RatioBounds (nuInit c ϑ Ξ v) (piHard c Ξ) 3 100 ∧
          0.206 < 2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi) ∧
          nuInit c ϑ Ξ v {x | |slabCoord v x| ≤ 9 / 20} ≤ ENNReal.ofReal (3 / 100) ∧
          ENNReal.ofReal (2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi)) ≤
            piHard c Ξ {x | |slabCoord v x| ≤ 7 / 25} := by
  intro ϑ hϑ
  refine forChosenConstants_mono (fun c _ _ _ _ _ _ hP => ?_) SampQueryLB.WarmSLC.proposition_4_2
  obtain ⟨⟨n0, hn0⟩, _, _⟩ := hP
  refine ⟨n0, fun n hn Ξ hΞ v hv => ?_⟩
  have hH := ((hn0 n hn).2.1 Ξ hΞ (lastLvl n)).1
  exact lemma_7_1_core c hϑ Ξ hH v hv

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution :
    ∀ ϑ : ℝ → ℝ, IsSlabProfile ϑ →
      ForChosenConstants fun c => ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∀ Ξ ∈ Eadm c n, ∀ v : Point n, ‖v‖ = 1 →
          IsProbabilityMeasure (nuInit c ϑ Ξ v) ∧
          HasSmoothPosEvenDensity (nuInit c ϑ Ξ v) ∧
          MeanZero (nuInit c ϑ Ξ v) ∧
          ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ Zinit c ϑ Ξ v ∧ Zinit c ϑ Ξ v ≤ 1 ∧
          RatioBounds (nuInit c ϑ Ξ v) (piHard c Ξ) 3 100 ∧
          0.206 < 2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi) ∧
          nuInit c ϑ Ξ v {x | |slabCoord v x| ≤ 9 / 20} ≤ ENNReal.ofReal (3 / 100) ∧
          ENNReal.ofReal (2 * (7 / 25) * Real.exp (-(7 / 25 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi)) ≤
            piHard c Ξ {x | |slabCoord v x| ≤ 7 / 25} :=
  SampQueryLB.Dev.lemma_7_1_main

end
