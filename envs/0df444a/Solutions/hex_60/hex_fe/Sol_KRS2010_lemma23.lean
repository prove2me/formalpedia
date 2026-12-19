-- Prove2me | solution 1 for KRS2010.lemma23
-- status  : ACCEPTED   (prove)
-- author  : @doctosil
-- created : 2026-12-19T16:35:24.875933+00:00
-- url     : https://prove2.me/submissions/8770f166-e5d8-40c2-8d2d-3cde07da5ccb

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
import Theorems.hex_8d.hex_b0.Thm_Kyprianou_Ch05_killedLaplaceExponent_continuousOn
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

section Lemma23Helpers

private abbrev pi0 (π : ℝ → ℝ) (z : ℝ) : ℝ := if 0 < z then π z else 0

private lemma exp_sub_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - 1 + u ∧ Real.exp (-u) - 1 + u ≤ u ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-u)]
  · let f : ℝ → ℝ := fun t => t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hderiv : ∀ t : ℝ, HasDerivAt f (t + Real.exp (-t) - 1) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have ha : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t) - 1 + t) (-Real.exp (-t) + 1) t :=
        ((ha.sub_const 1).add (hasDerivAt_id' t)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t _ => by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)])
    have hle := hmono (mem_Ici.mpr le_rfl) hu hu
    dsimp only [f] at hle
    simp at hle
    linarith

private lemma jump_integrand_bound {θ z : ℝ} (hθ : 0 ≤ θ) (hz : 0 < z) :
    |Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z| ≤
      max (θ ^ 2 / 2) 1 * min 1 (z ^ 2) := by
  by_cases hz1 : z < 1
  · have hmem : z ∈ Ioo (0 : ℝ) 1 := ⟨hz, hz1⟩
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    have hmin : min 1 (z ^ 2) = z ^ 2 := min_eq_right (by nlinarith)
    have hb := exp_sub_one_add_bounds (mul_nonneg hθ hz.le)
    rw [neg_mul] at *
    rw [abs_of_nonneg hb.1, hmin]
    calc Real.exp (-(θ * z)) - 1 + θ * z
        ≤ (θ * z) ^ 2 / 2 := hb.2
      _ = (θ ^ 2 / 2) * z ^ 2 := by ring
      _ ≤ max (θ ^ 2 / 2) 1 * z ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg z)
  · have hnot : z ∉ Ioo (0 : ℝ) 1 := fun h => hz1 h.2
    rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
    have hge1 : 1 ≤ z := le_of_not_gt hz1
    have hmin : min 1 (z ^ 2) = 1 := min_eq_left (by nlinarith)
    have he0 : 0 < Real.exp (-θ * z) := Real.exp_pos _
    have he1 : Real.exp (-θ * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hmin, mul_one, abs_le]
    constructor <;> linarith [le_max_right (θ ^ 2 / 2) 1]

private lemma one_sub_exp_div_antitone :
    AntitoneOn (fun u : ℝ => (1 - Real.exp (-u)) / u) (Ioi 0) := by
  have hderiv : ∀ u > (0 : ℝ),
      HasDerivAt (fun t : ℝ => (1 - Real.exp (-t)) / t)
        ((u * Real.exp (-u) - (1 - Real.exp (-u))) / u ^ 2) u := fun u hu => by
    have ha : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id' u).neg.exp
    have hnum : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub ha).congr_deriv (by ring)
    exact (hnum.div (hasDerivAt_id' u) hu.ne').congr_deriv (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hderiv u (by rwa [interior_Ioi] at hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => ?_)
  rw [interior_Ioi] at hu
  rw [(hderiv u hu).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg u)
  have h1 : (1 + u) * Real.exp (-u) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
    rw [← Real.exp_add] at this
    simpa [add_comm] using this
  linarith

private lemma lintegral_Iio_levy_eq {ν : Measure ℝ} {π : ℝ → ℝ}
    (hπ : KRS2010.LevyDensity ν π) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in Iio (0 : ℝ), g (-y) ∂ν) =
      ∫⁻ z in Ioi (0 : ℝ), g z * ENNReal.ofReal (pi0 π z) ∂volume := by
  have hπ₀_m : Measurable (fun y : ℝ => if y < 0 then ENNReal.ofReal (π (-y)) else 0) := by
    have hEq : (fun y : ℝ => if y < 0 then ENNReal.ofReal (π (-y)) else 0) =
        fun y : ℝ => ENNReal.ofReal (pi0 π (-y)) := by
      ext y; dsimp only [pi0]
      by_cases hy : y < 0
      · rw [if_pos hy, if_pos (neg_pos.mpr hy)]
      · rw [if_neg hy, if_neg (by linarith), ENNReal.ofReal_zero]
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp (hπ.1.comp measurable_neg)
  have h1 : (∫⁻ y in Iio (0 : ℝ), g (-y) ∂ν) =
      ∫⁻ y in Iio (0 : ℝ), g (-y) * ENNReal.ofReal (pi0 π (-y)) ∂volume := by
    rw [hπ.2.2, restrict_withDensity measurableSet_Iio,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hπ₀_m
        (Filter.Eventually.of_forall fun y => by split_ifs <;> simp)]
    refine setLIntegral_congr_fun measurableSet_Iio fun y hy => ?_
    have hy0 : y < 0 := mem_Iio.mp hy
    dsimp only [pi0, Pi.mul_apply]
    rw [if_pos hy0, if_pos (neg_pos.mpr hy0), mul_comm]
  rw [h1, ← lintegral_indicator measurableSet_Iio,
    ← lintegral_neg_eq_self (μ := volume)
      (f := (Iio (0 : ℝ)).indicator fun y => g (-y) * ENNReal.ofReal (pi0 π (-y))),
    ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext z
  by_cases hz : 0 < z
  · simp [Set.indicator_of_mem, hz, show -z ∈ Iio (0 : ℝ) from neg_lt_zero.mpr hz, pi0]
  · simp [Set.indicator_of_notMem, hz, show -z ∉ Iio (0 : ℝ) from by simp; linarith]

private lemma integral_Iio_levy_eq {ν : Measure ℝ} {π : ℝ → ℝ}
    (hπ : KRS2010.LevyDensity ν π) {h : ℝ → ℝ} :
    (∫ y in Iio (0 : ℝ), h (-y) ∂ν) =
      ∫ z in Ioi (0 : ℝ), h z * pi0 π z ∂volume := by
  have hρ_m : Measurable (fun y : ℝ => if y < 0 then ENNReal.ofReal (π (-y)) else 0) := by
    have hEq : (fun y : ℝ => if y < 0 then ENNReal.ofReal (π (-y)) else 0) =
        fun y : ℝ => ENNReal.ofReal (pi0 π (-y)) := by
      ext y; dsimp only [pi0]
      by_cases hy : y < 0
      · rw [if_pos hy, if_pos (neg_pos.mpr hy)]
      · rw [if_neg hy, if_neg (by linarith), ENNReal.ofReal_zero]
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp (hπ.1.comp measurable_neg)
  have hρ_lt : ∀ y : ℝ, (if y < 0 then ENNReal.ofReal (π (-y)) else 0) < ⊤ := fun y => by
    split_ifs <;> simp
  rw [hπ.2.2, restrict_withDensity measurableSet_Iio,
    integral_withDensity_eq_integral_toReal_smul hρ_m (Filter.Eventually.of_forall hρ_lt)]
  rw [← integral_indicator measurableSet_Iio,
    ← integral_neg_eq_self (μ := volume)
      (f := (Iio (0 : ℝ)).indicator fun y => (if y < 0 then ENNReal.ofReal (π (-y)) else 0).toReal • h (-y)),
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext z
  by_cases hz : 0 < z
  · simp [Set.indicator_of_mem, hz, show -z ∈ Iio (0 : ℝ) from neg_lt_zero.mpr hz,
      ENNReal.toReal_ofReal (hπ.2.1 z hz), pi0, mul_comm]
  · simp [Set.indicator_of_notMem, hz, show -z ∉ Iio (0 : ℝ) from by simp; linarith]

private lemma eval_elem_kernel_pos {θ b z : ℝ} (hb : 0 < b) (hθb : θ ≠ b) (hz : 0 < z) :
    (∫ x in Ioo (0 : ℝ) z, (1 - Real.exp (-θ * x)) * Real.exp (-b * (z - x)) ∂volume) =
      (1 - Real.exp (-b * z)) / b - (Real.exp (-b * z) - Real.exp (-θ * z)) / (θ - b) := by
  have hsub : θ - b ≠ 0 := sub_ne_zero.mpr hθb
  let F : ℝ → ℝ := fun x =>
    Real.exp (-b * z) * (Real.exp (b * x) / b + Real.exp ((b - θ) * x) / (θ - b))
  have hderiv : ∀ x : ℝ, HasDerivAt F ((1 - Real.exp (-θ * x)) * Real.exp (-b * (z - x))) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (b * t) / b) (Real.exp (b * x)) x :=
      ((((hasDerivAt_id' x).const_mul b).exp).div_const b).congr_deriv (by field_simp [hb.ne'])
    have h2 : HasDerivAt (fun t : ℝ => Real.exp ((b - θ) * t) / (θ - b)) (-Real.exp ((b - θ) * x)) x :=
      ((((hasDerivAt_id' x).const_mul (b - θ)).exp).div_const (θ - b)).congr_deriv (by
        have : b - θ = -(θ - b) := by ring
        rw [this]; field_simp [hsub])
    refine ((h1.add h2).const_mul (Real.exp (-b * z))).congr_deriv ?_
    have he1 : Real.exp (-b * z) * Real.exp (b * x) = Real.exp (-b * (z - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-b * z) * Real.exp ((b - θ) * x) =
        Real.exp (-θ * x) * Real.exp (-b * (z - x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  have hcont : Continuous (fun x : ℝ => (1 - Real.exp (-θ * x)) * Real.exp (-b * (z - x))) :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id')))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable 0 z)]
  dsimp only [F]
  have h1 : Real.exp (-b * z) * Real.exp (b * z) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-b * z) * Real.exp ((b - θ) * z) = Real.exp (-θ * z) := by
    rw [← Real.exp_add]; congr 1; ring
  have hz_eq : Real.exp (-b * z) * (Real.exp (b * z) / b + Real.exp ((b - θ) * z) / (θ - b)) =
      1 / b + Real.exp (-θ * z) / (θ - b) := by
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, h1, h2]
  have h0_eq : Real.exp (-b * z) * (Real.exp (b * 0) / b + Real.exp ((b - θ) * 0) / (θ - b)) =
      Real.exp (-b * z) / b + Real.exp (-b * z) / (θ - b) := by
    simp only [mul_zero, Real.exp_zero]; ring
  rw [hz_eq, h0_eq]
  ring

private lemma eval_elem_kernel_zero {θ z : ℝ} (hθ : 0 < θ) (hz : 0 < z) :
    (∫ x in Ioo (0 : ℝ) z, (1 - Real.exp (-θ * x)) ∂volume) =
      z - (1 - Real.exp (-θ * z)) / θ := by
  let F : ℝ → ℝ := fun x => x + Real.exp (-θ * x) / θ
  have hderiv : ∀ x : ℝ, HasDerivAt F (1 - Real.exp (-θ * x)) x := fun x => by
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-θ * t) / θ) (-Real.exp (-θ * x)) x :=
      ((((hasDerivAt_id' x).const_mul (-θ)).exp).div_const θ).congr_deriv (by field_simp [hθ.ne'])
    exact ((hasDerivAt_id' x).add h2).congr_deriv (by ring)
  have hcont : Continuous (fun x : ℝ => 1 - Real.exp (-θ * x)) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable 0 z)]
  dsimp only [F]; simp only [mul_zero, Real.exp_zero]
  field_simp [hθ.ne']; ring

private lemma elem_sub_eq {b x y : ℝ} (hb_nn : 0 ≤ b) (hxy : x ≤ y) :
    (∫ u in Ioo x y, Real.exp (-b * (y - u)) ∂volume) =
      if 0 < b then (1 - Real.exp (-b * (y - x))) / b else y - x := by
  split_ifs with hbp
  · let F : ℝ → ℝ := fun u => Real.exp (-b * (y - u)) / b
    have hderiv : ∀ u : ℝ, HasDerivAt F (Real.exp (-b * (y - u))) u := fun u => by
      have hlin : HasDerivAt (fun t : ℝ => -b * (y - t)) b u := by
        simpa using ((hasDerivAt_const u y).sub (hasDerivAt_id' u)).const_mul (-b)
      exact (hlin.exp.div_const b).congr_deriv (by field_simp [hbp.ne'])
    have hcont : Continuous (fun u : ℝ => Real.exp (-b * (y - u))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id'))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxy,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hcont.intervalIntegrable x y)]
    dsimp only [F]; simp only [sub_self, mul_zero, Real.exp_zero]; ring
  · have hb0 : b = 0 := le_antisymm (le_of_not_gt hbp) hb_nn
    subst hb0
    simp [hxy]

private lemma elem_exp_eq {b x y : ℝ} (hb_nn : 0 ≤ b) (hxy : x ≤ y) :
    Real.exp (b * x) * (∫ u in Ioo x y, Real.exp (-b * u) ∂volume) =
      if 0 < b then (1 - Real.exp (-b * (y - x))) / b else y - x := by
  split_ifs with hbp
  · let F : ℝ → ℝ := fun u => -Real.exp (-b * u) / b
    have hderiv : ∀ u : ℝ, HasDerivAt F (Real.exp (-b * u)) u := fun u => by
      have hlin : HasDerivAt (fun t : ℝ => -b * t) (-b) u := by
        simpa using (hasDerivAt_id' u).const_mul (-b)
      exact (hlin.exp.neg.div_const b).congr_deriv (by field_simp [hbp.ne'])
    have hcont : Continuous (fun u : ℝ => Real.exp (-b * u)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id')
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxy,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hcont.intervalIntegrable x y)]
    dsimp only [F]
    have h1 : Real.exp (b * x) * Real.exp (-b * x) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (b * x) * Real.exp (-b * y) = Real.exp (-b * (y - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : Real.exp (b * x) * (-Real.exp (-b * y) / b - -Real.exp (-b * x) / b) =
        (Real.exp (b * x) * Real.exp (-b * x) - Real.exp (b * x) * Real.exp (-b * y)) / b := by ring
    rw [heq, h1, h2]
  · have hb0 : b = 0 := le_antisymm (le_of_not_gt hbp) hb_nn
    subst hb0
    simp [hxy]

private lemma elem_lint_eq {b x y : ℝ} (hb_nn : 0 ≤ b) (hxy : x ≤ y) :
    (∫⁻ u in Ioo x y, ENNReal.ofReal (Real.exp (-b * (y - u))) ∂volume) =
      ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (y - x))) / b else y - x) := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-b * (y - u))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id'))
  have hInt : IntegrableOn (fun u : ℝ => Real.exp (-b * (y - u))) (Ioo x y) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← elem_sub_eq hb_nn hxy,
    ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]

private lemma pi0_nonneg {ν : Measure ℝ} {π : ℝ → ℝ} (hπ : KRS2010.LevyDensity ν π) (z : ℝ) :
    0 ≤ pi0 π z := by
  dsimp only [pi0]; split_ifs with hz; exact hπ.2.1 z hz; exact le_rfl

section LevyFacts

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

private lemma weight_lt (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) :
    (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (z ^ 2)) * ENNReal.ofReal (pi0 π z) ∂volume) < ⊤ := by
  have h2 : (∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (min 1 ((-y) ^ 2)) ∂X.ν) < ⊤ := by
    have : (fun y : ℝ => ENNReal.ofReal (min 1 ((-y) ^ 2))) =
        fun y : ℝ => ENNReal.ofReal (min 1 (y ^ 2)) := by ext y; simp
    rw [this]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) X.ν_integrable
  rwa [lintegral_Iio_levy_eq hπ (g := fun z => ENNReal.ofReal (min 1 (z ^ 2)))
    (ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_id.pow_const 2)))] at h2

private lemma weight_int (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) :
    IntegrableOn (fun z : ℝ => min 1 (z ^ 2) * pi0 π z) (Ioi 0) volume := by
  refine ⟨((measurable_const.min (measurable_id.pow_const 2)).mul hπ.1).aestronglyMeasurable, ?_⟩
  change (∫⁻ z in Ioi (0 : ℝ), ‖min 1 (z ^ 2) * pi0 π z‖ₑ ∂volume) < ⊤
  refine lt_of_eq_of_lt ?_ (weight_lt X π hπ)
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (le_min zero_le_one (sq_nonneg z)) (pi0_nonneg hπ z)),
    ENNReal.ofReal_mul (le_min zero_le_one (sq_nonneg z))]

private lemma pi0_tail_int (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    {x : ℝ} (hx : 0 < x) : IntegrableOn (pi0 π) (Ioi x) volume := by
  have hc : 0 < min 1 (x ^ 2) := lt_min zero_lt_one (pow_pos hx 2)
  refine (((weight_int X π hπ).mono_set (Ioi_subset_Ioi hx.le)).const_mul (min 1 (x ^ 2))⁻¹).mono'
    hπ.1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_of_nonneg (pi0_nonneg hπ z)]
  have hle : min 1 (x ^ 2) ≤ min 1 (z ^ 2) := min_le_min_left 1 (pow_le_pow_left₀ hx.le hz.le 2)
  calc pi0 π z = (min 1 (x ^ 2))⁻¹ * (min 1 (x ^ 2) * pi0 π z) := by field_simp [hc.ne']
    _ ≤ (min 1 (x ^ 2))⁻¹ * (min 1 (z ^ 2) * pi0 π z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (pi0_nonneg hπ z)) (inv_nonneg.mpr hc.le)

private lemma jump_int (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    IntegrableOn (fun z : ℝ => (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z)
      (Ioi 0) volume := by
  refine ((weight_int X π hπ).const_mul (max (θ ^ 2 / 2) 1)).mono'
    (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub measurable_const |>.add
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))).mul
      hπ.1).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pi0_nonneg hπ z)]
  calc |Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z| * pi0 π z
      ≤ (max (θ ^ 2 / 2) 1 * min 1 (z ^ 2)) * pi0 π z :=
        mul_le_mul_of_nonneg_right (jump_integrand_bound hθ hz) (pi0_nonneg hπ z)
    _ = max (θ ^ 2 / 2) 1 * (min 1 (z ^ 2) * pi0 π z) := mul_assoc _ _ _

private lemma psi_eq_pos (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (θ : ℝ) :
    X.ψ θ = X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 +
      ∫ z in Ioi (0 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume := by
  dsimp only [SpectrallyNegativeLevy.ψ, laplaceExponent]
  congr 1
  let h : ℝ → ℝ := fun z => Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z
  have hEq_Iio : Set.EqOn
      (fun y : ℝ => Real.exp (θ * y) - 1 - θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y)
      (fun y : ℝ => h (-y)) (Iio 0) := fun y hy => by
    dsimp only [h]
    have hy0 : y < 0 := mem_Iio.mp hy
    have hiff : y ∈ Ioo (-1 : ℝ) 1 ↔ -y ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_Ioo]; constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
    by_cases hmem : y ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]; simp [mul_neg, neg_mul]; ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]; simp [mul_neg, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Iio hEq_Iio, integral_Iio_levy_eq hπ (h := h)]

private lemma psi_split_one (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    X.ψ θ = X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 +
      (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) +
      (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume) := by
  rw [psi_eq_pos X π hπ θ]
  have hU : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext z; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hz; by_cases h1 : z < 1; exact Or.inl ⟨hz, h1⟩; exact Or.inr (le_of_not_gt h1)
    · rintro (⟨hz, _⟩ | h1); exact hz; linarith
  have hDisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun z h1 h2 => not_lt_of_ge (show 1 ≤ z from h2) h1.2
  rw [hU, setIntegral_union hDisj measurableSet_Ici
    ((jump_int X π hπ hθ).mono_set (by rw [hU]; exact subset_union_left))
    ((jump_int X π hπ hθ).mono_set (by rw [hU]; exact subset_union_right))]
  have h1 : (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) =
      ∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume :=
    setIntegral_congr_fun measurableSet_Ioo fun z hz => by rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
  have h2 : (∫ z in Ici (1 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) =
      ∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    exact setIntegral_congr_fun measurableSet_Ioi fun z hz => by
      rw [Set.indicator_of_notMem (fun h : z ∈ Ioo (0 : ℝ) 1 => not_lt_of_ge (show 1 < z from hz).le h.2), mul_zero, add_zero]
  rw [h1, h2]; ring

private lemma psi_continuousOn (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) :
    ContinuousOn X.ψ (Ici 0) := by
  intro θ₀ hθ₀
  let R : ℝ := θ₀ + 1
  have hJ_cont : ContinuousOn (fun θ : ℝ =>
      ∫ z in Ioi (0 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume)
      (Icc 0 R) := by
    refine continuousOn_of_dominated
      (bound := fun z => max (R ^ 2 / 2) 1 * (min 1 (z ^ 2) * pi0 π z)) ?_ ?_ ?_ ?_
    · intro θ _
      exact (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub measurable_const |>.add
        ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))).mul
        hπ.1).aestronglyMeasurable
    · intro θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pi0_nonneg hπ z)]
      have hmax : max (θ ^ 2 / 2) 1 ≤ max (R ^ 2 / 2) 1 :=
        max_le_max_right 1 (div_le_div_of_nonneg_right (pow_le_pow_left₀ hθ.1 hθ.2 2) (by norm_num))
      calc |Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z| * pi0 π z
          ≤ (max (θ ^ 2 / 2) 1 * min 1 (z ^ 2)) * pi0 π z :=
            mul_le_mul_of_nonneg_right (jump_integrand_bound hθ.1 hz) (pi0_nonneg hπ z)
        _ ≤ max (R ^ 2 / 2) 1 * (min 1 (z ^ 2) * pi0 π z) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hmax
              (mul_nonneg (le_min zero_le_one (sq_nonneg z)) (pi0_nonneg hπ z))
    · exact (weight_int X π hπ).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
      exact (((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).sub continuous_const).add
        ((continuous_id.mul continuous_const).mul continuous_const)).mul continuous_const |>.continuousOn
  have hTot : ContinuousOn (fun θ : ℝ => X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 +
      ∫ z in Ioi (0 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume)
      (Icc 0 R) :=
    ((continuousOn_const.mul continuousOn_id).add
      ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2)).add hJ_cont
  have hIcc_mem : Icc 0 R ∈ 𝓝[Ici (0 : ℝ)] θ₀ :=
    mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, show θ₀ < R by dsimp only [R]; linarith,
      fun θ ⟨h1, h2⟩ => ⟨h2, le_of_lt h1⟩⟩
  exact ((hTot.continuousWithinAt ⟨hθ₀, by dsimp only [R]; linarith⟩).mono_of_mem_nhdsWithin hIcc_mem).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ => psi_eq_pos X π hπ θ)
    (psi_eq_pos X π hπ θ₀)

private lemma psi_tendsto_atTop (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) :
    Tendsto X.ψ atTop atTop := by
  let Ctail : ℝ := ∫ z in Ioi (1 : ℝ), pi0 π z ∂volume
  have hIoi1_int : IntegrableOn (pi0 π) (Ioi 1) volume := pi0_tail_int X π hπ one_pos
  have hCtail_nn : 0 ≤ Ctail := setIntegral_nonneg measurableSet_Ioi fun z _ => pi0_nonneg hπ z
  have hTail_ge : ∀ θ : ℝ, 0 ≤ θ →
      -Ctail ≤ ∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume := fun θ hθ => by
    rw [show -Ctail = ∫ z in Ioi (1 : ℝ), (-1) * pi0 π z ∂volume by
      rw [← integral_neg]; congr 1; ext z; ring]
    have hIntR : IntegrableOn (fun z => (Real.exp (-θ * z) - 1) * pi0 π z) (Ioi 1) volume :=
      ((jump_int X π hπ hθ).mono_set (fun z hz => show (0 : ℝ) < z by linarith [mem_Ioi.mp hz])).congr_fun
        (fun z hz => by
          dsimp only
          rw [Set.indicator_of_notMem (fun h : z ∈ Ioo (0 : ℝ) 1 => not_lt_of_ge (mem_Ioi.mp hz).le h.2),
            mul_zero, add_zero]) measurableSet_Ioi
    refine setIntegral_mono_on (hIoi1_int.const_mul (-1)) hIntR measurableSet_Ioi fun z _ =>
      mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-θ * z)]) (pi0_nonneg hπ z)
  by_cases hσ_pos : 0 < X.σ
  · refine tendsto_atTop_mono' atTop (f₁ := fun θ : ℝ => X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 - Ctail) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with θ hθ
      rw [psi_split_one X π hπ hθ]
      have hnn : 0 ≤ ∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume :=
        setIntegral_nonneg measurableSet_Ioo fun z hz =>
          mul_nonneg (by rw [neg_mul]; exact (exp_sub_one_add_bounds (mul_nonneg hθ hz.1.le)).1) (pi0_nonneg hπ z)
      linarith [hTail_ge θ hθ]
    · refine tendsto_atTop_atTop.mpr fun M => ?_
      let A := X.σ ^ 2 / 2
      have hA : 0 < A := by positivity
      refine ⟨max 1 ((|X.c| + |M| + Ctail + 1) / A), fun θ hθ => ?_⟩
      have hθ1 : 1 ≤ θ := le_trans (le_max_left _ _) hθ
      have hθA : |X.c| + |M| + Ctail + 1 ≤ A * θ := by
        have := le_trans (le_max_right _ _) hθ
        rwa [div_le_iff₀ hA, mul_comm] at this
      have hc_ge : -|X.c| * θ ≤ X.c * θ := by nlinarith [neg_abs_le X.c]
      have hM_le : M ≤ |M| := le_abs_self M
      have hsq_eq : X.σ ^ 2 * θ ^ 2 / 2 = (A * θ) * θ := by dsimp only [A]; ring
      rw [hsq_eq]
      nlinarith [sq_nonneg θ, hCtail_nn, abs_nonneg M, abs_nonneg X.c]
  · have hσ0 : X.σ = 0 := le_antisymm (le_of_not_gt hσ_pos) X.σ_nonneg
    have hL_eq_Ioo : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂X.ν) =
        ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (z * pi0 π z) ∂volume := by
      have hEq := lintegral_Iio_levy_eq hπ (g := (Ioo (0 : ℝ) 1).indicator fun z => ENNReal.ofReal z)
        (ENNReal.measurable_ofReal.indicator measurableSet_Ioo)
      have hL : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂X.ν) =
          ∫⁻ y in Iio (0 : ℝ), ((Ioo (0 : ℝ) 1).indicator fun z => ENNReal.ofReal z) (-y) ∂X.ν := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Iio]
        congr 1; ext y
        by_cases h : y ∈ Ioo (-1 : ℝ) 0
        · have hmy : -y ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr h.2, by linarith [h.1]⟩
          simp [Set.indicator_of_mem, h, show y ∈ Iio (0 : ℝ) from h.2, hmy, abs_of_neg h.2]
        · by_cases hy : y < 0
          · have hmy : -y ∉ Ioo (0 : ℝ) 1 := fun hm => h ⟨by linarith [hm.2], hy⟩
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, show y ∈ Iio (0 : ℝ) from hy, hmy]
          · simp [Set.indicator_of_notMem, h, show y ∉ Iio (0 : ℝ) from hy]
      have hR : (∫⁻ z in Ioi (0 : ℝ), ((Ioo (0 : ℝ) 1).indicator fun z => ENNReal.ofReal z) z *
            ENNReal.ofReal (pi0 π z) ∂volume) =
          ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (z * pi0 π z) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext z
        by_cases hz : z ∈ Ioo (0 : ℝ) 1
        · simp [Set.indicator_of_mem, hz, show z ∈ Ioi (0 : ℝ) from hz.1, pi0, hz.1, ENNReal.ofReal_mul hz.1.le]
        · by_cases hz0 : 0 < z
          · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz, show z ∈ Ioi (0 : ℝ) from hz0]
          · simp [Set.indicator_of_notMem, hz, show z ∉ Ioi (0 : ℝ) from hz0]
      rw [hL, hEq, hR]
    by_cases hBV : X.BoundedVariation
    · have hdrift_pos : 0 < X.drift := by
        by_contra hle; exact hX ⟨hBV, Or.inl (le_of_not_gt hle)⟩
      have hzπ_int : IntegrableOn (fun z : ℝ => z * pi0 π z) (Ioo 0 1) volume := by
        refine ⟨(measurable_id.mul hπ.1).aestronglyMeasurable, ?_⟩
        change (∫⁻ z in Ioo (0 : ℝ) 1, ‖z * pi0 π z‖ₑ ∂volume) < ⊤
        have hlt : (∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (z * pi0 π z) ∂volume) < ⊤ :=
          hL_eq_Ioo ▸ hBV.2
        refine lt_of_eq_of_lt ?_ hlt
        refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hz.1.le (pi0_nonneg hπ z))]
      have hdrift_eq : X.drift = X.c + ∫ z in Ioo (0 : ℝ) 1, z * pi0 π z ∂volume := by
        dsimp only [SpectrallyNegativeLevy.drift]
        have hIoo_eq : (∫ y in Ioo (-1 : ℝ) 0, y ∂X.ν) =
            ∫ y in Iio (0 : ℝ), (Ioo (-1 : ℝ) 0).indicator id y ∂X.ν := by
          rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Iio]
          congr 1; ext y
          by_cases h : y ∈ Ioo (-1 : ℝ) 0
          · simp [Set.indicator_of_mem, h, show y ∈ Iio (0 : ℝ) from h.2]
          · by_cases h0 : y < 0
            · simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, show y ∈ Iio (0 : ℝ) from h0]
            · simp [Set.indicator_of_notMem, h, show y ∉ Iio (0 : ℝ) from h0]
        rw [hIoo_eq]
        have hEq' : (∫ y in Iio (0 : ℝ), (Ioo (-1 : ℝ) 0).indicator id y ∂X.ν) =
            ∫ y in Iio (0 : ℝ), ((Ioo (0 : ℝ) 1).indicator fun z => -z) (-y) ∂X.ν :=
          setIntegral_congr_fun measurableSet_Iio fun y hy => by
            by_cases h : y ∈ Ioo (-1 : ℝ) 0
            · have hmy : -y ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hy, by linarith [h.1]⟩
              simp [Set.indicator_of_mem, h, hmy]
            · have hmy : -y ∉ Ioo (0 : ℝ) 1 := fun hm => h ⟨by linarith [hm.2], hy⟩
              simp [Set.indicator_of_notMem, h, hmy]
        rw [hEq', integral_Iio_levy_eq hπ (h := (Ioo (0 : ℝ) 1).indicator fun z => -z)]
        have hNeg : (∫ z in Ioi (0 : ℝ), ((Ioo (0 : ℝ) 1).indicator fun z => -z) z * pi0 π z ∂volume) =
            -(∫ z in Ioo (0 : ℝ) 1, z * pi0 π z ∂volume) := by
          rw [← integral_neg, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          congr 1; ext z
          by_cases hz : z ∈ Ioo (0 : ℝ) 1
          · simp [Set.indicator_of_mem, hz, hz.1, show z ∈ Ioi (0 : ℝ) from hz.1]
          · by_cases hz0 : 0 < z
            · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz, show z ∈ Ioi (0 : ℝ) from hz0]
            · simp [Set.indicator_of_notMem, hz, show z ∉ Ioi (0 : ℝ) from hz0]
        rw [hNeg]; ring
      have hSmall_tend : Tendsto (fun θ : ℝ =>
          ∫ z in Ioo (0 : ℝ) 1, ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume) atTop (𝓝 0) := by
        have hT := tendsto_integral_filter_of_dominated_convergence
          (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := fun θ z => ((1 - Real.exp (-θ * z)) / θ) * pi0 π z)
          (f := fun _ => (0 : ℝ)) (bound := fun z => z * pi0 π z) (l := atTop) ?_ ?_ hzπ_int ?_
        · simpa using hT
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with θ _
          exact (((measurable_const.sub (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id))).div_const θ).mul hπ.1).aestronglyMeasurable
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with θ hθ
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          have hθp : 0 < θ := by linarith
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg
            (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [hz.1] : -θ * z ≤ 0)]) hθp.le) (pi0_nonneg hπ z))]
          exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hθp).mpr (by linarith [Real.add_one_le_exp (-θ * z)])) (pi0_nonneg hπ z)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          have h1 : Tendsto (fun θ : ℝ => (1 - Real.exp (-θ * z)) / θ) atTop (𝓝 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id) ?_ ?_
            · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with θ hθ
              exact div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [hz.1] : -θ * z ≤ 0)]) (by linarith)
            · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with θ hθ
              exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-θ * z)]) (by linarith)
          simpa using h1.mul_const (pi0 π z)
      have hRatio : Tendsto (fun θ : ℝ => X.ψ θ / θ) atTop (𝓝 X.drift) := by
        have hLow : Tendsto (fun θ : ℝ => X.drift -
            (∫ z in Ioo (0 : ℝ) 1, ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume) - Ctail / θ)
            atTop (𝓝 X.drift) := by
          simpa using ((tendsto_const_nhds (x := X.drift)).sub hSmall_tend).sub
            ((tendsto_const_nhds (x := Ctail)).div_atTop tendsto_id)
        have hHigh : Tendsto (fun θ : ℝ => X.drift -
            ∫ z in Ioo (0 : ℝ) 1, ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume)
            atTop (𝓝 X.drift) := by
          simpa using (tendsto_const_nhds (x := X.drift)).sub hSmall_tend
        have hEq_div : ∀ θ : ℝ, 1 ≤ θ → X.ψ θ / θ = X.drift -
            (∫ z in Ioo (0 : ℝ) 1, ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume) +
            (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume) / θ := fun θ hθ => by
          have hθp : 0 < θ := by linarith
          rw [psi_split_one X π hπ hθp.le, hσ0]; simp only [zero_pow two_ne_zero, zero_mul, zero_div, add_zero]
          have hS_int : IntegrableOn (fun z : ℝ => ((1 - Real.exp (-θ * z)) / θ) * pi0 π z) (Ioo 0 1) volume :=
            hzπ_int.mono' (((measurable_const.sub (Real.continuous_exp.measurable.comp
              (measurable_const.mul measurable_id))).div_const θ).mul hπ.1).aestronglyMeasurable
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
                  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg
                    (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [hz.1] : -θ * z ≤ 0)]) hθp.le) (pi0_nonneg hπ z))]
                  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hθp).mpr (by linarith [Real.add_one_le_exp (-θ * z)])) (pi0_nonneg hπ z))
          have hIoo_div : (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ =
              (∫ z in Ioo (0 : ℝ) 1, z * pi0 π z ∂volume) -
                ∫ z in Ioo (0 : ℝ) 1, ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume := by
            rw [← integral_div, ← integral_sub hzπ_int hS_int]
            refine setIntegral_congr_fun measurableSet_Ioo fun z _ => by field_simp [hθp.ne']; ring
          have hTot_div : (X.c * θ + (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) +
              (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume)) / θ =
              X.c + (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ +
                (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume) / θ := by
            field_simp [hθp.ne']
          rw [hTot_div, hIoo_div, hdrift_eq]; ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with θ hθ
          rw [hEq_div θ hθ]
          have hT := div_le_div_of_nonneg_right (hTail_ge θ (by linarith)) (by linarith : 0 ≤ θ)
          have hneg : -Ctail / θ = -(Ctail / θ) := neg_div θ Ctail
          linarith
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with θ hθ
          rw [hEq_div θ hθ]
          have hnp : (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume) ≤ 0 :=
            setIntegral_nonpos measurableSet_Ioi fun z hz =>
              mul_nonpos_of_nonpos_of_nonneg
                (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hz] : -θ * z ≤ 0)]) (pi0_nonneg hπ z)
          linarith [div_nonpos_of_nonpos_of_nonneg hnp (by linarith : 0 ≤ θ)]
      exact tendsto_atTop_mono' atTop
        (f₁ := fun θ : ℝ => (X.drift / 2) * θ)
        (by filter_upwards [hRatio.eventually (lt_mem_nhds (by linarith : X.drift / 2 < X.drift)),
              Filter.eventually_gt_atTop (0 : ℝ)] with θ h1 hθ
            exact ((lt_div_iff₀ hθ).mp h1).le)
        (tendsto_id.const_mul_atTop (by linarith))
    · have hInf : (∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (z * pi0 π z) ∂volume) = ⊤ := by
        by_contra hne
        exact hBV ⟨hσ0, hL_eq_Ioo ▸ lt_top_iff_ne_top.mpr hne⟩
      refine tendsto_atTop_atTop.mpr fun M => ?_
      let target : ℝ := max M 0 + |X.c| + Ctail + 2
      have hSup : (⨆ n : ℕ, ∫⁻ z in Ioo (1 / ((n : ℝ) + 2)) 1, ENNReal.ofReal (z * pi0 π z) ∂volume) = ⊤ := by
        have hStep : ∀ n : ℕ, (∫⁻ z in Ioo (1 / ((n : ℝ) + 2)) 1, ENNReal.ofReal (z * pi0 π z) ∂volume) =
            ∫⁻ z, (Ioo (1 / ((n : ℝ) + 2)) 1).indicator (fun z => ENNReal.ofReal (z * pi0 π z)) z ∂volume :=
          fun n => (lintegral_indicator measurableSet_Ioo _).symm
        simp_rw [hStep]
        rw [← lintegral_iSup]
        · have hEq_iSup : (fun z => ⨆ n : ℕ, (Ioo (1 / ((n : ℝ) + 2)) 1).indicator
              (fun z => ENNReal.ofReal (z * pi0 π z)) z) =
              (Ioo (0 : ℝ) 1).indicator (fun z => ENNReal.ofReal (z * pi0 π z)) := by
            ext z
            by_cases hz : z ∈ Ioo (0 : ℝ) 1
            · rw [Set.indicator_of_mem hz]
              refine le_antisymm (iSup_le fun n => by
                by_cases hm : z ∈ Ioo (1 / ((n : ℝ) + 2)) 1
                · rw [Set.indicator_of_mem hm]
                · rw [Set.indicator_of_notMem hm]; exact zero_le) ?_
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz.1
              have hlt : 1 / ((n : ℝ) + 2) < z :=
                lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hn
              exact le_iSup_of_le n (by rw [Set.indicator_of_mem (show z ∈ Ioo (1 / ((n : ℝ) + 2)) 1 from ⟨hlt, hz.2⟩)])
            · rw [Set.indicator_of_notMem hz]
              refine le_antisymm (iSup_le fun n => by
                rw [Set.indicator_of_notMem (fun hm : z ∈ Ioo (1 / ((n : ℝ) + 2)) 1 => hz ⟨lt_trans (by positivity) hm.1, hm.2⟩)]) zero_le
          rw [hEq_iSup, lintegral_indicator measurableSet_Ioo, hInf]
        · intro n; exact (ENNReal.measurable_ofReal.comp (measurable_id.mul hπ.1)).indicator measurableSet_Ioo
        · intro m n hmn z
          refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) z
          intro u hu
          have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
          exact ⟨lt_of_le_of_lt hle hu.1, hu.2⟩
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp (by rw [hSup]; exact ENNReal.ofReal_lt_top (r := target))
      let δ : ℝ := 1 / ((n : ℝ) + 2)
      have hδ_pos : 0 < δ := by positivity
      have hπδ_int : IntegrableOn (pi0 π) (Ioo δ 1) volume :=
        (pi0_tail_int X π hπ hδ_pos).mono_set fun z hz => hz.1
      have hzπδ_int : IntegrableOn (fun z => z * pi0 π z) (Ioo δ 1) volume :=
        hπδ_int.mono' (measurable_id.mul hπ.1).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
              rw [Real.norm_of_nonneg (mul_nonneg (le_trans hδ_pos.le hz.1.le) (pi0_nonneg hπ z))]
              exact mul_le_of_le_one_left (pi0_nonneg hπ z) hz.2.le)
      have hInt_gt : target < ∫ z in Ioo δ 1, z * pi0 π z ∂volume := by
        rw [← ofReal_integral_eq_lintegral_ofReal hzπδ_int
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
              exact mul_nonneg (le_trans hδ_pos.le hz.1.le) (pi0_nonneg hπ z))] at hn
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp only [target]; positivity)).mp hn
      let Cδ : ℝ := ∫ z in Ioo δ 1, pi0 π z ∂volume
      refine ⟨max 1 (max Cδ 1), fun θ hθ => ?_⟩
      have hθ1 : 1 ≤ θ := le_trans (le_max_left _ _) hθ
      have hθC : Cδ ≤ θ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
      have hlow_Ioo : (∫ z in Ioo δ 1, z * pi0 π z ∂volume) - Cδ / θ ≤
          (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ := by
        have hJ_Ioo : IntegrableOn (fun z => (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z) (Ioo 0 1) volume :=
          ((jump_int X π hπ (θ := θ) (by linarith)).mono_set (fun z hz => hz.1)).congr_fun
            (fun z hz => by dsimp only; rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]) measurableSet_Ioo
        have hJ_δ : IntegrableOn (fun z => (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z) (Ioo δ 1) volume :=
          hJ_Ioo.mono_set fun z hz => ⟨lt_trans hδ_pos hz.1, hz.2⟩
        have h1 : (∫ z in Ioo δ 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) ≤
            ∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume :=
          setIntegral_mono_set hJ_Ioo
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
                exact mul_nonneg (by rw [neg_mul]; exact (exp_sub_one_add_bounds (by nlinarith [hz.1])).1) (pi0_nonneg hπ z))
            (Filter.Eventually.of_forall fun z hz => ⟨lt_trans hδ_pos hz.1, hz.2⟩)
        have hLin_δ : IntegrableOn (fun z => (θ * z - 1) * pi0 π z) (Ioo δ 1) volume :=
          ((hzπδ_int.const_mul θ).sub hπδ_int).congr
            (ae_restrict_of_forall_mem measurableSet_Ioo fun z _ => by dsimp only [Pi.sub_apply]; ring)
        have h2 : (∫ z in Ioo δ 1, (θ * z - 1) * pi0 π z ∂volume) ≤
            ∫ z in Ioo δ 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume :=
          setIntegral_mono_on hLin_δ hJ_δ measurableSet_Ioo fun z _ =>
            mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-θ * z)]) (pi0_nonneg hπ z)
        have h3 : (∫ z in Ioo δ 1, (θ * z - 1) * pi0 π z ∂volume) =
            θ * (∫ z in Ioo δ 1, z * pi0 π z ∂volume) - Cδ := by
          have : (fun z => (θ * z - 1) * pi0 π z) = fun z => θ * (z * pi0 π z) - pi0 π z := by ext z; ring
          rw [this, integral_sub (hzπδ_int.const_mul θ) hπδ_int, integral_const_mul]
        have h4 := div_le_div_of_nonneg_right (h3 ▸ le_trans h2 h1) (by linarith : 0 ≤ θ)
        have h5 : (θ * (∫ z in Ioo δ 1, z * pi0 π z ∂volume) - Cδ) / θ =
            (∫ z in Ioo δ 1, z * pi0 π z ∂volume) - Cδ / θ := by field_simp [show θ ≠ 0 by linarith]
        linarith
      have hψ_div : X.c - Ctail / θ + (∫ z in Ioo δ 1, z * pi0 π z ∂volume) - Cδ / θ ≤ X.ψ θ / θ := by
        rw [psi_split_one X π hπ (by linarith), hσ0]; simp only [zero_pow two_ne_zero, zero_mul, zero_div, add_zero]
        have hT := div_le_div_of_nonneg_right (hTail_ge θ (by linarith)) (by linarith : 0 ≤ θ)
        have hsplit : (X.c * θ + (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) +
            (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume)) / θ =
            X.c + (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ +
            (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume) / θ := by
          field_simp [show θ ≠ 0 by linarith]
        have hneg : -Ctail / θ = -(Ctail / θ) := neg_div θ Ctail
        rw [hsplit]; linarith [hlow_Ioo, hT, hneg]
      have hCδ_div : Cδ / θ ≤ 1 := (div_le_one (by linarith)).mpr hθC
      have hCt_div : Ctail / θ ≤ Ctail := div_le_self hCtail_nn hθ1
      have hge : max M 0 ≤ X.ψ θ / θ := by dsimp only [target] at hInt_gt; linarith [neg_abs_le X.c]
      have hmul := (le_div_iff₀ (by linarith : 0 < θ)).mp (le_trans (le_max_left _ _) hge)
      have h0_le : 0 ≤ X.ψ θ / θ := le_trans (le_max_right M 0) hge
      by_cases hM_nn : 0 ≤ M
      · nlinarith
      · have hψ_nn : 0 ≤ X.ψ θ := (le_div_iff₀ (by linarith : 0 < θ)).mp h0_le |> fun h => by linarith
        linarith

private lemma tail_int_of_root_zero (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) (hb : KRS2010.root X.ψ q 0) :
    IntegrableOn (fun z : ℝ => z * pi0 π z) (Ioi 1) volume ∧
      Tendsto (fun θ : ℝ => X.ψ θ / θ) (𝓝[>] 0)
        (𝓝 (X.c - ∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume)) ∧
      0 ≤ X.c - ∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume := by
  have hψ0 : X.ψ 0 = 0 := by dsimp only [SpectrallyNegativeLevy.ψ, laplaceExponent]; simp
  have hq0 : q = 0 := by rw [← hb.1.2, hψ0]
  have hψ_cont := psi_continuousOn X π hπ
  have hψ_atTop := psi_tendsto_atTop X hX π hπ
  have hψ_nn : ∀ θ : ℝ, 0 ≤ θ → 0 ≤ X.ψ θ := fun θ hθ => by
    rcases eq_or_lt_of_le hθ with rfl | hθp
    · rw [hψ0]
    · by_contra hneg
      obtain ⟨M, hM⟩ := ((hψ_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))).and
        (Filter.eventually_ge_atTop θ)).exists
      have hmem : (0 : ℝ) ∈ Icc (X.ψ θ) (X.ψ M) := ⟨le_of_lt (lt_of_not_ge hneg), le_of_lt hM.1⟩
      obtain ⟨r, hr, hψr⟩ := intermediate_value_Icc hM.2 (hψ_cont.mono fun u hu => le_trans hθ hu.1) hmem
      have hle := hb.2 ⟨le_trans hθ hr.1, hψr.trans hq0.symm⟩
      linarith [hr.1]
  have hK_int : IntegrableOn (fun z : ℝ => z ^ 2 * pi0 π z) (Ioo 0 1) volume :=
    ((weight_int X π hπ).mono_set (fun z hz => hz.1)).congr_fun
      (fun z hz => by dsimp only; rw [min_eq_right (by nlinarith [hz.1, hz.2])]) measurableSet_Ioo
  let K : ℝ := ∫ z in Ioo (0 : ℝ) 1, z ^ 2 * pi0 π z ∂volume
  have hK_nn : 0 ≤ K := setIntegral_nonneg measurableSet_Ioo fun z _ => mul_nonneg (sq_nonneg z) (pi0_nonneg hπ z)
  have hIoo_le : ∀ θ : ℝ, 0 < θ →
      (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ ≤ (θ / 2) * K := by
    intro θ hθ
    have hInt : IntegrableOn (fun z : ℝ => (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z) (Ioo 0 1) volume :=
      ((jump_int X π hπ hθ.le).mono_set (fun z hz => hz.1)).congr_fun
        (fun z hz => by dsimp only; rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]) measurableSet_Ioo
    have hle : (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) ≤ (θ ^ 2 / 2) * K := by
      rw [show (θ ^ 2 / 2) * K = ∫ z in Ioo (0 : ℝ) 1, (θ ^ 2 / 2) * (z ^ 2 * pi0 π z) ∂volume from
        (integral_const_mul _ _).symm]
      refine setIntegral_mono_on hInt (hK_int.const_mul _) measurableSet_Ioo fun z hz => ?_
      have hbd := (exp_sub_one_add_bounds (mul_nonneg hθ.le hz.1.le)).2
      rw [neg_mul]
      calc (Real.exp (-(θ * z)) - 1 + θ * z) * pi0 π z
          ≤ ((θ * z) ^ 2 / 2) * pi0 π z := mul_le_mul_of_nonneg_right hbd (pi0_nonneg hπ z)
        _ = (θ ^ 2 / 2) * (z ^ 2 * pi0 π z) := by ring
    calc (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ
        ≤ ((θ ^ 2 / 2) * K) / θ := div_le_div_of_nonneg_right hle hθ.le
      _ = (θ / 2) * K := by field_simp [hθ.ne']
  have hIoi1_int : ∀ θ : ℝ, 0 < θ →
      IntegrableOn (fun z : ℝ => ((1 - Real.exp (-θ * z)) / θ) * pi0 π z) (Ioi 1) volume := fun θ hθ =>
    ((pi0_tail_int X π hπ one_pos).const_mul (1 / θ)).mono'
      (((measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).div_const θ).mul hπ.1).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          have h1 : 0 ≤ 1 - Real.exp (-θ * z) := by
            linarith [Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hz] : -θ * z ≤ 0)]
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg h1 hθ.le) (pi0_nonneg hπ z))]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-θ * z)]) hθ.le) (pi0_nonneg hπ z))
  have hψ_div_eq : ∀ θ : ℝ, 0 < θ →
      X.ψ θ / θ = X.c + X.σ ^ 2 * θ / 2 +
        (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ -
        (∫ z in Ioi (1 : ℝ), ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume) := fun θ hθ => by
    rw [psi_split_one X π hπ hθ.le]
    have hT : (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume) / θ =
        -(∫ z in Ioi (1 : ℝ), ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume) := by
      rw [← integral_div, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ => by ring
    have hS : (X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 +
        (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) +
        (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume)) / θ =
        X.c + X.σ ^ 2 * θ / 2 +
        (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ +
        (∫ z in Ioi (1 : ℝ), (Real.exp (-θ * z) - 1) * pi0 π z ∂volume) / θ := by
      field_simp [hθ.ne']
    rw [hS, hT]; ring
  let B : ℝ := X.c + X.σ ^ 2 / 2 + K / 2
  have hI_le_B : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      (∫ z in Ioi (1 : ℝ), ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume) ≤ B := fun θ hθ hθ1 => by
    have h2 : 0 ≤ X.ψ θ / θ := div_nonneg (hψ_nn θ hθ.le) hθ.le
    rw [hψ_div_eq θ hθ] at h2
    have h3 := hIoo_le θ hθ
    dsimp only [B]; nlinarith [sq_nonneg X.σ, hK_nn]
  let θn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hθn_pos : ∀ n : ℕ, 0 < θn n := fun n => by dsimp only [θn]; positivity
  have hθn_le1 : ∀ n : ℕ, θn n ≤ 1 := fun n => by
    dsimp only [θn]; rw [div_le_one (by positivity)]; linarith
  have hL_le : (∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (z * pi0 π z) ∂volume) ≤ ENNReal.ofReal B := by
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n z =>
      ENNReal.ofReal (((1 - Real.exp (-θn n * z)) / θn n) * pi0 π z)
    have hEq_sup : ∀ z ∈ Ioi (1 : ℝ), (⨆ n : ℕ, fn n z) = ENNReal.ofReal (z * pi0 π z) := fun z hz => by
      have hz0 : 0 ≤ z := by linarith [mem_Ioi.mp hz]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 - Real.exp (-θn n * z) ≤ θn n * z := by linarith [Real.add_one_le_exp (-θn n * z)]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hθn_pos n)).mpr (by linarith)) (pi0_nonneg hπ z)
      · have hLow : Tendsto (fun n : ℕ => ENNReal.ofReal ((z - (z ^ 2 / 2) * θn n) * pi0 π z))
            atTop (𝓝 (ENNReal.ofReal (z * pi0 π z))) := by
          have h1 : Tendsto (fun n : ℕ => z - (z ^ 2 / 2) * θn n) atTop (𝓝 z) := by
            simpa [θn] using (tendsto_const_nhds (x := z)).sub
              (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (z ^ 2 / 2))
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h1.mul_const (pi0 π z))
        refine le_of_tendsto hLow (Filter.Eventually.of_forall fun n => le_iSup_of_le n ?_)
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (pi0_nonneg hπ z))
        have hbd := (exp_sub_one_add_bounds (mul_nonneg (hθn_pos n).le hz0)).2
        rw [neg_mul, le_div_iff₀ (hθn_pos n)]
        nlinarith
    have hfn_m : ∀ n : ℕ, Measurable (fn n) := fun n =>
      ENNReal.measurable_ofReal.comp
        (((measurable_const.sub (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).div_const (θn n)).mul hπ.1)
    have hfn_mono : ∀ n : ℕ, ∀ᵐ z ∂volume.restrict (Ioi (1 : ℝ)), fn n z ≤ fn n.succ z := fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hzp : 0 < z := by linarith [mem_Ioi.mp hz]
      have hθ_le : θn n.succ ≤ θn n := by
        dsimp only [θn]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      have hanti := one_sub_exp_div_antitone
        (mul_pos (hθn_pos n.succ) hzp) (mul_pos (hθn_pos n) hzp)
        (mul_le_mul_of_nonneg_right hθ_le hzp.le)
      dsimp only [fn]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (pi0_nonneg hπ z))
      have h1 : (1 - Real.exp (-θn n * z)) / θn n =
          z * ((1 - Real.exp (-(θn n * z))) / (θn n * z)) := by
        rw [neg_mul]; field_simp [(hθn_pos n).ne', hzp.ne']
      have h2 : (1 - Real.exp (-θn n.succ * z)) / θn n.succ =
          z * ((1 - Real.exp (-(θn n.succ * z))) / (θn n.succ * z)) := by
        rw [neg_mul]; field_simp [(hθn_pos n.succ).ne', hzp.ne']
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hanti hzp.le
    calc (∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (z * pi0 π z) ∂volume)
        = ∫⁻ z in Ioi (1 : ℝ), ⨆ n : ℕ, fn n z ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioi fun z hz => (hEq_sup z hz).symm
      _ = ⨆ n : ℕ, ∫⁻ z in Ioi (1 : ℝ), fn n z ∂volume :=
          lintegral_iSup_ae hfn_m hfn_mono
      _ ≤ ENNReal.ofReal B := by
          refine iSup_le fun n => ?_
          have hnn : ∀ᵐ z ∂volume.restrict (Ioi (1 : ℝ)),
              0 ≤ ((1 - Real.exp (-θn n * z)) / θn n) * pi0 π z := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            exact mul_nonneg (div_nonneg
              (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [hθn_pos n, mem_Ioi.mp hz] : -θn n * z ≤ 0)])
              (hθn_pos n).le) (pi0_nonneg hπ z)
          rw [← ofReal_integral_eq_lintegral_ofReal (hIoi1_int (θn n) (hθn_pos n)) hnn]
          exact ENNReal.ofReal_le_ofReal (hI_le_B (θn n) (hθn_pos n) (hθn_le1 n))
  have hzπ_int1 : IntegrableOn (fun z : ℝ => z * pi0 π z) (Ioi 1) volume := by
    refine ⟨(measurable_id.mul hπ.1).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in Ioi (1 : ℝ), ‖z * pi0 π z‖ₑ ∂volume) < ⊤
    refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt hL_le ENNReal.ofReal_lt_top)
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by linarith [mem_Ioi.mp hz]) (pi0_nonneg hπ z))]
  have hTend_I : Tendsto (fun θ : ℝ => ∫ z in Ioi (1 : ℝ), ((1 - Real.exp (-θ * z)) / θ) * pi0 π z ∂volume)
      (𝓝[>] 0) (𝓝 (∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => z * pi0 π z) ?_ ?_ hzπ_int1 ?_
    · filter_upwards [self_mem_nhdsWithin] with θ _
      exact (((measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).div_const θ).mul hπ.1).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hθp : 0 < θ := hθ
      have h1 : 0 ≤ 1 - Real.exp (-θ * z) := by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hz] : -θ * z ≤ 0)]
      have h2 : 1 - Real.exp (-θ * z) ≤ θ * z := by linarith [Real.add_one_le_exp (-θ * z)]
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg h1 hθp.le) (pi0_nonneg hπ z))]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hθp).mpr (by linarith)) (pi0_nonneg hπ z)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 ≤ z := by linarith [mem_Ioi.mp hz]
      have h1 : Tendsto (fun θ : ℝ => (1 - Real.exp (-θ * z)) / θ) (𝓝[>] 0) (𝓝 z) := by
        have hId0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
          (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        have hLo : Tendsto (fun θ : ℝ => z - (z ^ 2 / 2) * θ) (𝓝[>] 0) (𝓝 z) := by
          simpa using (tendsto_const_nhds (x := z)).sub (hId0.const_mul (z ^ 2 / 2))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo tendsto_const_nhds ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with θ hθ
          have hθp : 0 < θ := hθ
          have hbd := (exp_sub_one_add_bounds (mul_nonneg hθp.le hz0)).2
          rw [neg_mul, le_div_iff₀ hθp]; nlinarith
        · filter_upwards [self_mem_nhdsWithin] with θ hθ
          have hθp : 0 < θ := hθ
          exact (div_le_iff₀ hθp).mpr (by linarith [Real.add_one_le_exp (-θ * z)])
      exact h1.mul_const (pi0 π z)
  have hTend_S : Tendsto (fun θ : ℝ =>
      (∫ z in Ioo (0 : ℝ) 1, (Real.exp (-θ * z) - 1 + θ * z) * pi0 π z ∂volume) / θ)
      (𝓝[>] 0) (𝓝 0) := by
    have hId0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hHi : Tendsto (fun θ : ℝ => (θ / 2) * K) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hId0.div_const 2).mul_const K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθp : 0 < θ := hθ
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioo fun z hz =>
        mul_nonneg (by rw [neg_mul]; exact (exp_sub_one_add_bounds (mul_nonneg hθp.le hz.1.le)).1) (pi0_nonneg hπ z)) hθp.le
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact hIoo_le θ hθ
  have hTend_ψ : Tendsto (fun θ : ℝ => X.ψ θ / θ) (𝓝[>] 0)
      (𝓝 (X.c - ∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume)) := by
    have hLin : Tendsto (fun θ : ℝ => X.σ ^ 2 * θ / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul (X.σ ^ 2)).div_const 2
    have hTot := (((tendsto_const_nhds (x := X.c)).add hLin).add hTend_S).sub hTend_I
    simp only [add_zero] at hTot
    exact hTot.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun θ hθ => (hψ_div_eq θ hθ).symm)
  exact ⟨hzπ_int1, hTend_ψ, ge_of_tendsto hTend_ψ (Filter.Eventually.mono self_mem_nhdsWithin fun θ hθ =>
    div_nonneg (hψ_nn θ (le_of_lt hθ)) (le_of_lt hθ))⟩

private lemma ladderDensity_eq_pi0 (π : ℝ → ℝ) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    KRS2010.ladderDensity π b x = ∫ s in Ioi (0 : ℝ), Real.exp (-b * s) * pi0 π (x + s) ∂volume :=
  setIntegral_congr_fun measurableSet_Ioi fun s hs => by
    dsimp only [pi0]; rw [if_pos (add_pos hx (mem_Ioi.mp hs))]

private lemma ladderDensity_nonneg (π : ℝ → ℝ) {ν : Measure ℝ} (hπ : KRS2010.LevyDensity ν π)
    (b : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ KRS2010.ladderDensity π b x := by
  rw [ladderDensity_eq_pi0 π b hx]
  exact setIntegral_nonneg measurableSet_Ioi fun s _ =>
    mul_nonneg (Real.exp_pos _).le (pi0_nonneg hπ (x + s))

private lemma ladderDensity_meas_zero (π : ℝ → ℝ) {ν : Measure ℝ} (hπ : KRS2010.LevyDensity ν π)
    (b : ℝ) : Measurable (fun x : ℝ => if 0 < x then KRS2010.ladderDensity π b x else 0) := by
  have hF_m : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-b * p.2) * pi0 π (p.1 + p.2)) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      (hπ.1.comp (measurable_fst.add measurable_snd))).stronglyMeasurable
  have hG_m : Measurable (fun x : ℝ => ∫ s in Ioi (0 : ℝ), Real.exp (-b * s) * pi0 π (x + s) ∂volume) :=
    (hF_m.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hEq : (fun x : ℝ => if 0 < x then KRS2010.ladderDensity π b x else 0) =
      fun x : ℝ => if 0 < x then ∫ s in Ioi (0 : ℝ), Real.exp (-b * s) * pi0 π (x + s) ∂volume else 0 := by
    ext x; split_ifs with hx
    · exact ladderDensity_eq_pi0 π b hx
    · rfl
  rw [hEq]
  exact Measurable.ite measurableSet_Ioi hG_m measurable_const

private lemma lintegral_shift_Ioi (f : ℝ → ℝ≥0∞) (x : ℝ) :
    (∫⁻ s in Ioi (0 : ℝ), f (x + s) ∂volume) = ∫⁻ y in Ioi x, f y ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h := lintegral_add_left_eq_self (μ := volume) (g := x)
    (f := (Ioi x).indicator f)
  rw [← h]; congr 1; ext s
  by_cases hs : 0 < s
  · simp [Set.indicator_of_mem, show s ∈ Ioi (0 : ℝ) from hs, show x + s ∈ Ioi x by change x < x + s; linarith]
  · simp [Set.indicator_of_notMem, show s ∉ Ioi (0 : ℝ) from hs, show x + s ∉ Ioi x by change ¬ x < x + s; linarith]

private lemma ladderDensity_integrable_slice (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ)
    (hπ : KRS2010.LevyDensity X.ν π) {b : ℝ} (hb_nn : 0 ≤ b) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => Real.exp (-b * s) * pi0 π (x + s)) (Ioi 0) volume := by
  refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
    (hπ.1.comp (measurable_const.add measurable_id))).aestronglyMeasurable, ?_⟩
  change (∫⁻ s in Ioi (0 : ℝ), ‖Real.exp (-b * s) * pi0 π (x + s)‖ₑ ∂volume) < ⊤
  have hEq : (∫⁻ s in Ioi (0 : ℝ), ‖Real.exp (-b * s) * pi0 π (x + s)‖ₑ ∂volume) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * s) * pi0 π (x + s)) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun s _ => by
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pi0_nonneg hπ _))]
  rw [hEq]
  have hLe : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * s) * pi0 π (x + s)) ∂volume) ≤
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (pi0 π (x + s)) ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ENNReal.ofReal_le_ofReal (by
      have hle1 : Real.exp (-b * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs, hb_nn])
      nlinarith [pi0_nonneg hπ (x + s)])
  have hFin : (∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) ∂volume) < ⊤ := by
    refine lt_of_eq_of_lt ?_ (pi0_tail_int X π hπ hx).2
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (pi0_nonneg hπ y)]
  rw [lintegral_shift_Ioi (fun y => ENNReal.ofReal (pi0 π y)) x] at hLe
  exact lt_of_le_of_lt hLe hFin

private lemma ladderDensity_ofReal (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ)
    (hπ : KRS2010.LevyDensity X.ν π) {b : ℝ} (hb_nn : 0 ≤ b) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (KRS2010.ladderDensity π b x) =
      ∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * (y - x)) * pi0 π y) ∂volume := by
  rw [ladderDensity_eq_pi0 π b hx,
    ofReal_integral_eq_lintegral_ofReal (ladderDensity_integrable_slice X π hπ hb_nn hx)
      (Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (pi0_nonneg hπ _))]
  have h := lintegral_shift_Ioi (fun y => ENNReal.ofReal (Real.exp (-b * (y - x)) * pi0 π y)) x
  simpa [add_sub_cancel_left] using h

private lemma ladderDensity_tonelli (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ)
    (hπ : KRS2010.LevyDensity X.ν π) {b : ℝ} (hb_nn : 0 ≤ b) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in Ioi (0 : ℝ), g x * ENNReal.ofReal (KRS2010.ladderDensity π b x) ∂volume) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (pi0 π y) *
        (∫⁻ x in Ioo (0 : ℝ) y, g x * ENNReal.ofReal (Real.exp (-b * (y - x))) ∂volume) ∂volume := by
  let H : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    if 0 < x ∧ x < y then g x * ENNReal.ofReal (Real.exp (-b * (y - x))) * ENNReal.ofReal (pi0 π y) else 0
  have hH_m : Measurable (Function.uncurry H) :=
    Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd))
      (((hg.comp measurable_fst).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_snd.sub measurable_fst))))).mul
        (ENNReal.measurable_ofReal.comp (hπ.1.comp measurable_snd)))
      measurable_const
  have hL : (∫⁻ x in Ioi (0 : ℝ), g x * ENNReal.ofReal (KRS2010.ladderDensity π b x) ∂volume) =
      ∫⁻ x, ∫⁻ y, H x y ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hx), ladderDensity_ofReal X π hπ hb_nn hx,
        ← lintegral_const_mul (g x) (f := fun y => ENNReal.ofReal (Real.exp (-b * (y - x)) * pi0 π y))
          (ENNReal.measurable_ofReal.comp
            ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.sub measurable_const))).mul hπ.1)),
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y => ?_
      dsimp only [H]
      by_cases hxy : x < y
      · simp [Set.indicator_of_mem, mem_Ioi.mpr hxy, hx, hxy, pi0, lt_trans hx hxy, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      · simp [Set.indicator_of_notMem, show y ∉ Ioi x from hxy, hxy]
    · simp [Set.indicator_of_notMem, show x ∉ Ioi (0 : ℝ) from hx, H, hx]
  have hR : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (pi0 π y) *
        (∫⁻ x in Ioo (0 : ℝ) y, g x * ENNReal.ofReal (Real.exp (-b * (y - x))) ∂volume) ∂volume) =
      ∫⁻ y, ∫⁻ x, H x y ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hy), ← lintegral_const_mul (ENNReal.ofReal (pi0 π y))
        (f := fun x => g x * ENNReal.ofReal (Real.exp (-b * (y - x))))
        (hg.mul (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.sub measurable_id))))),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x => ?_
      dsimp only [H]
      by_cases hxy : x ∈ Ioo (0 : ℝ) y
      · rw [Set.indicator_of_mem hxy, if_pos (mem_Ioo.mp hxy)]; ring
      · rw [Set.indicator_of_notMem hxy, if_neg (mt mem_Ioo.mpr hxy)]
    · simp [Set.indicator_of_notMem, show y ∉ Ioi (0 : ℝ) from hy, H,
        show ∀ x, ¬ (0 < x ∧ x < y) from fun x h => hy (lt_trans h.1 h.2)]
  rw [hL, hR]
  exact lintegral_lintegral_swap hH_m.aemeasurable

private lemma kernel_fin (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b) {x : ℝ} (hx : 0 < x) :
    (∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) *
      ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (y - x))) / b else y - x) ∂volume) < ⊤ := by
  split_ifs with hbp
  · have hLe : (∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) * ENNReal.ofReal ((1 - Real.exp (-b * (y - x))) / b) ∂volume) ≤
        ENNReal.ofReal (1 / b) * ∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [mul_comm]
      gcongr
      linarith [Real.exp_pos (-b * (y - x))]
    have hFin : (∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) ∂volume) < ⊤ := by
      refine lt_of_eq_of_lt ?_ (pi0_tail_int X π hπ hx).2
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (pi0_nonneg hπ y)]
    exact lt_of_le_of_lt hLe (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFin)
  · have hb0 : b = 0 := le_antisymm (le_of_not_gt hbp) hb.1.1
    subst hb0
    have hInt1 := (tail_int_of_root_zero X hX q π hπ hb).1
    have hLe : (∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) * ENNReal.ofReal (y - x) ∂volume) ≤
        ∫⁻ y in Ioi x, ENNReal.ofReal (y * pi0 π y) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [← ENNReal.ofReal_mul (pi0_nonneg hπ y)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [pi0_nonneg hπ y, hx])
    have hIoc : (∫⁻ y in Ioc x 1, ENNReal.ofReal (y * pi0 π y) ∂volume) < ⊤ := by
      by_cases hx1 : x < 1
      · have h1 := (pi0_tail_int X π hπ hx).mono_set (fun y hy => hy.1 : Ioc x 1 ⊆ Ioi x)
        have h2 : IntegrableOn (fun y => y * pi0 π y) (Ioc x 1) volume :=
          h1.mono' (measurable_id.mul hπ.1).aestronglyMeasurable
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
                rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hy.1]) (pi0_nonneg hπ y))]
                exact mul_le_of_le_one_left (pi0_nonneg hπ y) hy.2)
        refine lt_of_eq_of_lt ?_ h2.2
        refine setLIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by linarith [hy.1]) (pi0_nonneg hπ y))]
      · rw [Ioc_eq_empty_of_le (le_of_not_gt hx1), setLIntegral_empty]; simp
    have hIoi : (∫⁻ y in Ioi (max x 1), ENNReal.ofReal (y * pi0 π y) ∂volume) < ⊤ := by
      refine lt_of_eq_of_lt ?_ (hInt1.mono_set (Ioi_subset_Ioi (le_max_right x 1))).2
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by linarith [le_trans (le_max_right x 1) (mem_Ioi.mp hy).le]) (pi0_nonneg hπ y))]
    have hU : Ioi x ⊆ Ioc x 1 ∪ Ioi (max x 1) := fun y hy => by
      by_cases h1 : y ≤ 1; exact Or.inl ⟨hy, h1⟩; exact Or.inr (max_lt hy (lt_of_not_ge h1))
    exact lt_of_le_of_lt hLe (lt_of_le_of_lt (le_trans (lintegral_mono_set hU) (lintegral_union_le _ _ _))
      (ENNReal.add_lt_top.mpr ⟨hIoc, hIoi⟩))

private lemma ladderDensity_tail_conj7 (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (KRS2010.ladderDensity π b) (Ioi x) ∧
      KRS2010.tail (KRS2010.ladderDensity π b) x =
        Real.exp (b * x) * ∫ y in Ioi x, Real.exp (-b * y) * KRS2010.tail π y := by
  have hb_nn : 0 ≤ b := hb.1.1
  let lad := KRS2010.ladderDensity π b
  let lad₀ : ℝ → ℝ := fun u => if 0 < u then lad u else 0
  have hLHS : (∫⁻ u in Ioi x, ENNReal.ofReal (lad u) ∂volume) =
      ∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) *
        ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (y - x))) / b else y - x) ∂volume := by
    have h1 := ladderDensity_tonelli X π hπ hb_nn (g := (Ioi x).indicator fun _ => 1)
      (measurable_const.indicator measurableSet_Ioi)
    have hEqL : (∫⁻ u in Ioi x, ENNReal.ofReal (lad u) ∂volume) =
        ∫⁻ u in Ioi (0 : ℝ), (Ioi x).indicator (fun _ => 1) u * ENNReal.ofReal (lad u) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext u
      by_cases hu : x < u
      · simp [Set.indicator_of_mem, mem_Ioi.mpr hu, mem_Ioi.mpr (lt_trans hx hu)]
      · by_cases hu0 : 0 < u <;> simp [Set.indicator_of_notMem, Set.indicator_of_mem, show u ∉ Ioi x from hu, show u ∈ Ioi (0 : ℝ) ↔ 0 < u from Iff.rfl, hu0]
    rw [hEqL, h1, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    by_cases hy : x < y
    · simp only [Set.indicator_of_mem (mem_Ioi.mpr (lt_trans hx hy)), Set.indicator_of_mem (mem_Ioi.mpr hy)]
      congr 1
      have hIn : (∫⁻ u in Ioo (0 : ℝ) y, (Ioi x).indicator (fun _ => 1) u *
            ENNReal.ofReal (Real.exp (-b * (y - u))) ∂volume) =
          ∫⁻ u in Ioo x y, ENNReal.ofReal (Real.exp (-b * (y - u))) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext u
        by_cases hmem : u ∈ Ioo x y
        · simp [Set.indicator_of_mem, hmem, show u ∈ Ioo (0 : ℝ) y from ⟨lt_trans hx hmem.1, hmem.2⟩,
            show u ∈ Ioi x from hmem.1]
        · by_cases h0y : u ∈ Ioo (0 : ℝ) y
          · have hnux : u ∉ Ioi x := fun hux => hmem ⟨hux, h0y.2⟩
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, h0y, hnux, hmem]
          · simp [Set.indicator_of_notMem, h0y, hmem]
      rw [hIn, elem_lint_eq hb_nn hy.le]
    · simp only [Set.indicator_of_notMem (show y ∉ Ioi x from hy)]
      by_cases hy0 : 0 < y
      · simp only [Set.indicator_of_mem (mem_Ioi.mpr hy0)]
        have h0 : (∫⁻ u in Ioo (0 : ℝ) y, (Ioi x).indicator (fun _ => 1) u *
            ENNReal.ofReal (Real.exp (-b * (y - u))) ∂volume) = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun u hu => by
            simp [Set.indicator_of_notMem (show u ∉ Ioi x from fun hux => hy (lt_trans hux hu.2))]]
          simp
        rw [h0, mul_zero]
      · simp [Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy0)]
  have hLad_int : IntegrableOn lad (Ioi x) volume := by
    have hEq_m : Set.EqOn lad lad₀ (Ioi x) := fun u hu => by
      dsimp only [lad₀]; rw [if_pos (lt_trans hx (mem_Ioi.mp hu))]
    refine ⟨(ladderDensity_meas_zero π hπ b).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hEq_m hu).symm), ?_⟩
    change (∫⁻ u in Ioi x, ‖lad u‖ₑ ∂volume) < ⊤
    refine lt_of_eq_of_lt ?_ (hLHS ▸ kernel_fin X hX q π hπ b hb hx)
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (ladderDensity_nonneg π hπ b (lt_trans hx (mem_Ioi.mp hu)))]
  have hTail_eq : ∀ y > (0 : ℝ),
      ENNReal.ofReal (KRS2010.tail π y) = ∫⁻ z in Ioi y, ENNReal.ofReal (pi0 π z) ∂volume := fun y hy => by
    dsimp only [KRS2010.tail]
    have hcongr : (∫ z in Ioi y, π z ∂volume) = ∫ z in Ioi y, pi0 π z ∂volume :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz =>
        show π z = pi0 π z from (if_pos (lt_trans hy (mem_Ioi.mp hz))).symm
    rw [hcongr, ofReal_integral_eq_lintegral_ofReal (pi0_tail_int X π hπ hy) (Filter.Eventually.of_forall (pi0_nonneg hπ))]
  have hTail_nn : ∀ y > (0 : ℝ), 0 ≤ KRS2010.tail π y := fun y hy =>
    setIntegral_nonneg measurableSet_Ioi fun z hz => hπ.2.1 z (lt_trans hy (mem_Ioi.mp hz))
  have hRHS_lint : ENNReal.ofReal (Real.exp (b * x)) *
        (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * y) * KRS2010.tail π y) ∂volume) =
      ∫⁻ y in Ioi x, ENNReal.ofReal (pi0 π y) *
        ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (y - x))) / b else y - x) ∂volume := by
    have hSwap : (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * y)) *
          (∫⁻ z in Ioi y, ENNReal.ofReal (pi0 π z) ∂volume) ∂volume) =
        ∫⁻ z in Ioi x, ENNReal.ofReal (pi0 π z) *
          (∫⁻ y in Ioo x z, ENNReal.ofReal (Real.exp (-b * y)) ∂volume) ∂volume := by
      let J : ℝ → ℝ → ℝ≥0∞ := fun y z =>
        if x < y ∧ y < z then ENNReal.ofReal (Real.exp (-b * y)) * ENNReal.ofReal (pi0 π z) else 0
      have hJ_m : Measurable (Function.uncurry J) :=
        Measurable.ite
          ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd))
          ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_fst))).mul (ENNReal.measurable_ofReal.comp (hπ.1.comp measurable_snd)))
          measurable_const
      have h1 : (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * y)) *
            (∫⁻ z in Ioi y, ENNReal.ofReal (pi0 π z) ∂volume) ∂volume) = ∫⁻ y, ∫⁻ z, J y z ∂volume ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun y => ?_
        by_cases hy : x < y
        · rw [Set.indicator_of_mem (mem_Ioi.mpr hy), ← lintegral_const_mul (ENNReal.ofReal (Real.exp (-b * y)))
            (f := fun z => ENNReal.ofReal (pi0 π z)) (ENNReal.measurable_ofReal.comp hπ.1),
            ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun z => ?_
          dsimp only [J]
          by_cases hyz : y < z
          · simp [Set.indicator_of_mem, mem_Ioi.mpr hyz, hy, hyz]
          · simp [Set.indicator_of_notMem, show z ∉ Ioi y from hyz, hyz]
        · simp [Set.indicator_of_notMem, show y ∉ Ioi x from hy, J, hy]
      have h2 : (∫⁻ z in Ioi x, ENNReal.ofReal (pi0 π z) *
            (∫⁻ y in Ioo x z, ENNReal.ofReal (Real.exp (-b * y)) ∂volume) ∂volume) = ∫⁻ z, ∫⁻ y, J y z ∂volume ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun z => ?_
        by_cases hz : x < z
        · rw [Set.indicator_of_mem (mem_Ioi.mpr hz), ← lintegral_const_mul (ENNReal.ofReal (pi0 π z))
            (f := fun y => ENNReal.ofReal (Real.exp (-b * y))) (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))),
            ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun y => ?_
          dsimp only [J]
          by_cases hmem : y ∈ Ioo x z
          · rw [Set.indicator_of_mem hmem, if_pos (mem_Ioo.mp hmem), mul_comm]
          · rw [Set.indicator_of_notMem hmem, if_neg (mt mem_Ioo.mpr hmem)]
        · simp [Set.indicator_of_notMem, show z ∉ Ioi x from hz, J,
            show ∀ y, ¬ (x < y ∧ y < z) from fun y h => hz (lt_trans h.1 h.2)]
      rw [h1, h2]; exact lintegral_lintegral_swap hJ_m.aemeasurable
    calc ENNReal.ofReal (Real.exp (b * x)) *
          (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * y) * KRS2010.tail π y) ∂volume)
        = ENNReal.ofReal (Real.exp (b * x)) *
            (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * y)) *
              (∫⁻ z in Ioi y, ENNReal.ofReal (pi0 π z) ∂volume) ∂volume) := by
          congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hTail_eq y (lt_trans hx (mem_Ioi.mp hy))]
      _ = ENNReal.ofReal (Real.exp (b * x)) *
            (∫⁻ z in Ioi x, ENNReal.ofReal (pi0 π z) *
              (∫⁻ y in Ioo x z, ENNReal.ofReal (Real.exp (-b * y)) ∂volume) ∂volume) := by rw [hSwap]
      _ = ∫⁻ z in Ioi x, ENNReal.ofReal (pi0 π z) *
            (ENNReal.ofReal (Real.exp (b * x)) *
              (∫⁻ y in Ioo x z, ENNReal.ofReal (Real.exp (-b * y)) ∂volume)) ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => by ring
      _ = ∫⁻ z in Ioi x, ENNReal.ofReal (pi0 π z) *
            ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (z - x))) / b else z - x) ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
          congr 1
          have hcont : Continuous (fun y : ℝ => Real.exp (-b * y)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id')
          have hInt_y : (∫⁻ y in Ioo x z, ENNReal.ofReal (Real.exp (-b * y)) ∂volume) =
              ENNReal.ofReal (∫ y in Ioo x z, Real.exp (-b * y) ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal
              (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
          rw [hInt_y, ← ENNReal.ofReal_mul (Real.exp_pos _).le, elem_exp_eq hb_nn (mem_Ioi.mp hz).le]
  have hRHS_int : IntegrableOn (fun y : ℝ => Real.exp (-b * y) * KRS2010.tail π y) (Ioi x) volume := by
    have hTail_m : Measurable (fun y : ℝ => ∫ z in Ioi y, pi0 π z ∂volume) := by
      have hF : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 < p.2 then pi0 π p.2 else 0) :=
        (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (hπ.1.comp measurable_snd) measurable_const).stronglyMeasurable
      have hEq : (fun y : ℝ => ∫ z in Ioi y, pi0 π z ∂volume) =
          fun y : ℝ => ∫ z, (if y < z then pi0 π z else 0) ∂volume := by
        ext y; rw [← integral_indicator measurableSet_Ioi]; congr 1
      rw [hEq]
      exact (hF.integral_prod_right (ν := volume)).measurable
    have hEq_t : Set.EqOn (fun y => Real.exp (-b * y) * KRS2010.tail π y)
        (fun y => Real.exp (-b * y) * ∫ z in Ioi y, pi0 π z ∂volume) (Ioi x) := fun y hy => by
      dsimp only [KRS2010.tail]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun z hz =>
        show π z = pi0 π z from (if_pos (lt_trans (lt_trans hx (mem_Ioi.mp hy)) (mem_Ioi.mp hz))).symm
    refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul hTail_m).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => (hEq_t hy).symm), ?_⟩
    change (∫⁻ y in Ioi x, ‖Real.exp (-b * y) * KRS2010.tail π y‖ₑ ∂volume) < ⊤
    have hFin : (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * y) * KRS2010.tail π y) ∂volume) < ⊤ := by
      have hpos : ENNReal.ofReal (Real.exp (b * x)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hlt := hRHS_lint ▸ kernel_fin X hX q π hπ b hb hx
      by_contra hge
      have htop : (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b * y) * KRS2010.tail π y) ∂volume) = ⊤ :=
        top_le_iff.mp (le_of_not_gt hge)
      rw [htop, ENNReal.mul_top hpos] at hlt
      exact lt_irrefl _ hlt
    refine lt_of_eq_of_lt ?_ hFin
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hTail_nn y (lt_trans hx (mem_Ioi.mp hy))))]
  refine ⟨hLad_int, ?_⟩
  have hOf : ENNReal.ofReal (KRS2010.tail lad x) =
      ENNReal.ofReal (Real.exp (b * x) * ∫ y in Ioi x, Real.exp (-b * y) * KRS2010.tail π y) := by
    conv_lhs => rw [KRS2010.tail]
    rw [ofReal_integral_eq_lintegral_ofReal hLad_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact ladderDensity_nonneg π hπ b (lt_trans hx (mem_Ioi.mp hu))),
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal hRHS_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          exact mul_nonneg (Real.exp_pos _).le (hTail_nn y (lt_trans hx (mem_Ioi.mp hy)))),
      hLHS, hRHS_lint]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun u hu => ladderDensity_nonneg π hπ b (lt_trans hx (mem_Ioi.mp hu)))
    (mul_nonneg (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Ioi fun y hy => mul_nonneg (Real.exp_pos _).le (hTail_nn y (lt_trans hx (mem_Ioi.mp hy)))))).mp hOf

private lemma ladderDensity_rho_meas (π : ℝ → ℝ) {ν : Measure ℝ} (hπ : KRS2010.LevyDensity ν π) (b : ℝ) :
    Measurable (fun x : ℝ => if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0) := by
  have hEq : (fun x : ℝ => if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0) =
      fun x : ℝ => ENNReal.ofReal (if 0 < x then KRS2010.ladderDensity π b x else 0) := by
    ext x; split_ifs <;> simp
  rw [hEq]
  exact ENNReal.measurable_ofReal.comp (ladderDensity_meas_zero π hπ b)

private lemma ladderDensity_min_lt (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) (b : ℝ) (hb : KRS2010.root X.ψ q b) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 x)
      ∂(volume.withDensity fun x : ℝ => if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0)) < ⊤ := by
  have hb_nn : 0 ≤ b := hb.1.1
  have hρ_m := ladderDensity_rho_meas π hπ b
  rw [restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ_m
      (Filter.Eventually.of_forall fun _ => by split_ifs <;> simp)]
  have hEq : (∫⁻ x in Ioi (0 : ℝ),
        ((fun x : ℝ => if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0) *
          fun x => ENNReal.ofReal (min 1 x)) x ∂volume) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 x) * ENNReal.ofReal (KRS2010.ladderDensity π b x) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx => by
      dsimp only [Pi.mul_apply]; rw [if_pos (mem_Ioi.mp hx), mul_comm]
  rw [hEq, ladderDensity_tonelli X π hπ hb_nn (g := fun x => ENNReal.ofReal (min 1 x))
    (ENNReal.measurable_ofReal.comp (measurable_const.min measurable_id))]
  have hU : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hy; by_cases h1 : y < 1; exact Or.inl ⟨hy, h1⟩; exact Or.inr (le_of_not_gt h1)
    · rintro (⟨hy, _⟩ | h1); exact hy; linarith
  have hDisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge (show 1 ≤ y from h2) h1.2
  rw [hU, lintegral_union measurableSet_Ici hDisj]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hLe : (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (pi0 π y) *
          (∫⁻ x in Ioo (0 : ℝ) y, ENNReal.ofReal (min 1 x) * ENNReal.ofReal (Real.exp (-b * (y - x))) ∂volume) ∂volume) ≤
        ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (min 1 (y ^ 2)) * ENNReal.ofReal (pi0 π y) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [mul_comm]
      have hIn : (∫⁻ x in Ioo (0 : ℝ) y, ENNReal.ofReal (min 1 x) * ENNReal.ofReal (Real.exp (-b * (y - x))) ∂volume) ≤
          ∫⁻ _ in Ioo (0 : ℝ) y, ENNReal.ofReal y ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have h1 : ENNReal.ofReal (Real.exp (-b * (y - x))) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.2, hb_nn]))
        have h2 : ENNReal.ofReal (min 1 x) ≤ ENNReal.ofReal y :=
          ENNReal.ofReal_le_ofReal (le_trans (min_le_right _ _) hx.2.le)
        simpa using mul_le_mul' h2 h1
      have hIn' : (∫⁻ x in Ioo (0 : ℝ) y, ENNReal.ofReal (min 1 x) * ENNReal.ofReal (Real.exp (-b * (y - x))) ∂volume) ≤
          ENNReal.ofReal (min 1 (y ^ 2)) := by
        refine le_trans hIn ?_
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hy.1.le, ← sq,
          min_eq_right (by nlinarith [hy.1, hy.2])]
      gcongr
    exact lt_of_le_of_lt hLe (lt_of_le_of_lt (lintegral_mono_set fun y hy => hy.1) (weight_lt X π hπ))
  · rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    have hLe : (∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (pi0 π y) *
          (∫⁻ x in Ioo (0 : ℝ) y, ENNReal.ofReal (min 1 x) * ENNReal.ofReal (Real.exp (-b * (y - x))) ∂volume) ∂volume) ≤
        ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (pi0 π y) *
          ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (y - 0))) / b else y - 0) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hIn : (∫⁻ x in Ioo (0 : ℝ) y, ENNReal.ofReal (min 1 x) * ENNReal.ofReal (Real.exp (-b * (y - x))) ∂volume) ≤
          ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (y - 0))) / b else y - 0) := by
        rw [← elem_lint_eq hb_nn (by linarith [mem_Ioi.mp hy] : (0 : ℝ) ≤ y)]
        refine lintegral_mono fun x => ?_
        have h1 : ENNReal.ofReal (min 1 x) ≤ 1 := ENNReal.ofReal_le_one.mpr (min_le_left _ _)
        simpa using mul_le_mul_left h1 _
      gcongr
    have hFin : (∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (pi0 π y) *
          ENNReal.ofReal (if 0 < b then (1 - Real.exp (-b * (y - 0))) / b else y - 0) ∂volume) < ⊤ := by
      split_ifs with hbp
      · have hDom : (∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (pi0 π y) *
            ENNReal.ofReal ((1 - Real.exp (-b * (y - 0))) / b) ∂volume) ≤
            ENNReal.ofReal (1 / b) * ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (pi0 π y) ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
          rw [mul_comm]
          gcongr
          linarith [Real.exp_pos (-b * (y - 0))]
        have hP : (∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (pi0 π y) ∂volume) < ⊤ := by
          refine lt_of_eq_of_lt ?_ (pi0_tail_int X π hπ one_pos).2
          refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
          rw [← ofReal_norm, Real.norm_of_nonneg (pi0_nonneg hπ y)]
        exact lt_of_le_of_lt hDom (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP)
      · have hb0 : b = 0 := le_antisymm (le_of_not_gt hbp) hb_nn
        subst hb0
        refine lt_of_eq_of_lt ?_ (tail_int_of_root_zero X hX q π hπ hb).1.2
        refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        rw [sub_zero, ← ENNReal.ofReal_mul (pi0_nonneg hπ y), mul_comm (pi0 π y) y,
          ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by linarith [mem_Ioi.mp hy]) (pi0_nonneg hπ y))]
    exact lt_of_le_of_lt hLe hFin

private lemma ladderDensity_wh (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) (b : ℝ) (hb : KRS2010.root X.ψ q b)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (θ - b) * ((if 0 < b then q / b else X.c - ∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume) +
      (X.σ ^ 2 / 2) * θ +
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-θ * x))
        ∂(volume.withDensity fun x : ℝ => if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0)) =
      X.ψ θ - q := by
  by_cases hθb : θ = b
  · subst hθb; simp [hb.1.2]
  have hb_nn : 0 ≤ b := hb.1.1
  let lad := KRS2010.ladderDensity π b
  let νlad : Measure ℝ := volume.withDensity fun x : ℝ => if 0 < x then ENNReal.ofReal (lad x) else 0
  have hρ_m := ladderDensity_rho_meas π hπ b
  have hρ_lt : ∀ x : ℝ, (if 0 < x then ENNReal.ofReal (lad x) else 0) < ⊤ := fun x => by
    split_ifs <;> simp
  have hInt_k : (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νlad) =
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) * lad x ∂volume := by
    dsimp only [νlad]
    rw [restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul hρ_m (Filter.Eventually.of_forall hρ_lt)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [if_pos (mem_Ioi.mp hx), ENNReal.toReal_ofReal (ladderDensity_nonneg π hπ b (mem_Ioi.mp hx)),
      smul_eq_mul, mul_comm]
  have hBound_1e : ∀ x > (0 : ℝ), 0 ≤ 1 - Real.exp (-θ * x) ∧
      1 - Real.exp (-θ * x) ≤ max θ 1 * min 1 x := fun x hx => by
    refine ⟨by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -θ * x ≤ 0)], ?_⟩
    by_cases hx1 : x ≤ 1
    · rw [min_eq_right hx1]
      calc 1 - Real.exp (-θ * x) ≤ θ * x := by linarith [Real.add_one_le_exp (-θ * x)]
        _ ≤ max θ 1 * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le
    · rw [min_eq_left (le_of_not_ge hx1), mul_one]
      linarith [Real.exp_pos (-θ * x), le_max_right θ 1]
  have hFin_lad : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-θ * x)) * lad x) ∂volume) < ⊤ := by
    have hLe : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-θ * x)) * lad x) ∂volume) ≤
        ENNReal.ofReal (max θ 1) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 x) ∂νlad := by
      dsimp only [νlad]
      rw [restrict_withDensity measurableSet_Ioi,
        lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ_m
          (Filter.Eventually.of_forall fun _ => by split_ifs <;> simp),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxp : 0 < x := mem_Ioi.mp hx
      dsimp only [Pi.mul_apply]
      rw [if_pos hxp, ENNReal.ofReal_mul (hBound_1e x hxp).1,
        mul_comm (ENNReal.ofReal (lad x)), ← mul_assoc]
      gcongr
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hBound_1e x hxp).2
    exact lt_of_le_of_lt hLe (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ladderDensity_min_lt X hX q π hπ b hb))
  have hInt_lad_k : IntegrableOn (fun x : ℝ => (1 - Real.exp (-θ * x)) * lad x) (Ioi 0) volume := by
    have hEq_m : Set.EqOn (fun x => (1 - Real.exp (-θ * x)) * lad x)
        (fun x => (1 - Real.exp (-θ * x)) * (if 0 < x then lad x else 0)) (Ioi 0) := fun x hx => by
      dsimp only; rw [if_pos (mem_Ioi.mp hx)]
    refine ⟨((measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).mul (ladderDensity_meas_zero π hπ b)).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (hEq_m hx).symm), ?_⟩
    change (∫⁻ x in Ioi (0 : ℝ), ‖(1 - Real.exp (-θ * x)) * lad x‖ₑ ∂volume) < ⊤
    refine lt_of_eq_of_lt ?_ hFin_lad
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hBound_1e x (mem_Ioi.mp hx)).1
      (ladderDensity_nonneg π hπ b (mem_Ioi.mp hx)))]
  let E : ℝ → ℝ := fun z =>
    if 0 < b then (1 - Real.exp (-b * z)) / b - (Real.exp (-b * z) - Real.exp (-θ * z)) / (θ - b)
    else z - (1 - Real.exp (-θ * z)) / θ
  have hE_eq : ∀ z > (0 : ℝ),
      (∫ x in Ioo (0 : ℝ) z, (1 - Real.exp (-θ * x)) * Real.exp (-b * (z - x)) ∂volume) = E z := fun z hz => by
    dsimp only [E]; split_ifs with hbp
    · exact eval_elem_kernel_pos hbp hθb hz
    · have hb0 : b = 0 := le_antisymm (le_of_not_gt hbp) hb_nn
      subst hb0
      simpa using eval_elem_kernel_zero (lt_of_le_of_ne hθ (Ne.symm hθb)) hz
  have hE_nn : ∀ z > (0 : ℝ), 0 ≤ E z := fun z hz => by
    rw [← hE_eq z hz]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx =>
      mul_nonneg (hBound_1e x hx.1).1 (Real.exp_pos _).le
  have hE_m : Measurable E := by
    dsimp only [E]; split_ifs with hbp
    · exact ((measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).div_const b).sub
        (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).div_const (θ - b))
    · exact measurable_id.sub
        ((measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).div_const θ)
  have hLint_k : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-θ * x)) * lad x) ∂volume) =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (E z * pi0 π z) ∂volume := by
    have hEq1 : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-θ * x)) * lad x) ∂volume) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - Real.exp (-θ * x)) * ENNReal.ofReal (lad x) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx => ENNReal.ofReal_mul (hBound_1e x (mem_Ioi.mp hx)).1
    rw [hEq1, ladderDensity_tonelli X π hπ hb_nn (g := fun x => ENNReal.ofReal (1 - Real.exp (-θ * x)))
      (ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hcont : Continuous (fun x : ℝ => (1 - Real.exp (-θ * x)) * Real.exp (-b * (z - x))) :=
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id')))
    have hIn : (∫⁻ x in Ioo (0 : ℝ) z, ENNReal.ofReal (1 - Real.exp (-θ * x)) *
          ENNReal.ofReal (Real.exp (-b * (z - x))) ∂volume) = ENNReal.ofReal (E z) := by
      rw [← hE_eq z (mem_Ioi.mp hz), ofReal_integral_eq_lintegral_ofReal
        (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact mul_nonneg (hBound_1e x hx.1).1 (Real.exp_pos _).le)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun x hx =>
        (ENNReal.ofReal_mul (hBound_1e x hx.1).1).symm
    rw [hIn, ← ENNReal.ofReal_mul (pi0_nonneg hπ z), mul_comm]
  have hE_int : IntegrableOn (fun z : ℝ => E z * pi0 π z) (Ioi 0) volume := by
    refine ⟨(hE_m.mul hπ.1).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in Ioi (0 : ℝ), ‖E z * pi0 π z‖ₑ ∂volume) < ⊤
    have hEq_f : (∫⁻ z in Ioi (0 : ℝ), ‖E z * pi0 π z‖ₑ ∂volume) =
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (E z * pi0 π z) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun z hz => by
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hE_nn z (mem_Ioi.mp hz)) (pi0_nonneg hπ z))]
    rw [hEq_f, ← hLint_k]
    exact hFin_lad
  have hInt_eq_E : (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νlad) =
      ∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume := by
    rw [hInt_k]
    have hOf : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) * lad x ∂volume) =
        ENNReal.ofReal (∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt_lad_k
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact mul_nonneg (hBound_1e x (mem_Ioi.mp hx)).1 (ladderDensity_nonneg π hπ b (mem_Ioi.mp hx))),
        ofReal_integral_eq_lintegral_ofReal hE_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            exact mul_nonneg (hE_nn z (mem_Ioi.mp hz)) (pi0_nonneg hπ z)),
        hLint_k]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun x hx =>
        mul_nonneg (hBound_1e x (mem_Ioi.mp hx)).1 (ladderDensity_nonneg π hπ b (mem_Ioi.mp hx)))
      (setIntegral_nonneg measurableSet_Ioi fun z hz =>
        mul_nonneg (hE_nn z (mem_Ioi.mp hz)) (pi0_nonneg hπ z))).mp hOf
  rw [hInt_eq_E]
  split_ifs with hbp
  · have hAlg : (θ - b) * (∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume) =
        (∫ z in Ioi (0 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) -
        (θ / b) * (∫ z in Ioi (0 : ℝ), (Real.exp (-b * z) - 1 + b * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (jump_int X π hπ hθ) ((jump_int X π hπ hb_nn).const_mul (θ / b))]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      dsimp only [E]; rw [if_pos hbp]
      have hsub : θ - b ≠ 0 := sub_ne_zero.mpr hθb
      field_simp [hbp.ne', hsub]; ring
    have h1 := psi_eq_pos X π hπ θ
    have h2 := psi_eq_pos X π hπ b
    rw [hb.1.2] at h2
    have hExpand : (θ - b) * (q / b + X.σ ^ 2 / 2 * θ + ∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume) =
        (θ - b) * (q / b + X.σ ^ 2 / 2 * θ) + (θ - b) * (∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume) := by ring
    rw [hExpand, hAlg]
    have hJ1 : (∫ z in Ioi (0 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) =
        X.ψ θ - X.c * θ - X.σ ^ 2 * θ ^ 2 / 2 := by linarith
    have hJ2 : (∫ z in Ioi (0 : ℝ), (Real.exp (-b * z) - 1 + b * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) =
        q - X.c * b - X.σ ^ 2 * b ^ 2 / 2 := by linarith
    rw [hJ1, hJ2]
    field_simp [hbp.ne']; ring
  · have hb0 : b = 0 := le_antisymm (le_of_not_gt hbp) hb_nn
    have hψ0 : X.ψ 0 = 0 := by dsimp only [SpectrallyNegativeLevy.ψ, laplaceExponent]; simp
    have hq0 : q = 0 := by rw [← hb.1.2, hb0, hψ0]
    subst hb0; subst hq0
    have hθp : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθb)
    have hAlg : θ * (∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume) =
        (∫ z in Ioi (0 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) +
        θ * (∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume) := by
      rw [← integral_const_mul, ← integral_const_mul]
      have hTail : (∫ z in Ioi (1 : ℝ), θ * (z * pi0 π z) ∂volume) =
          ∫ z in Ioi (0 : ℝ), (Ici (1 : ℝ)).indicator (fun z => θ * (z * pi0 π z)) z ∂volume := by
        rw [setIntegral_congr_set Ioi_ae_eq_Ici,
          ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
        congr 1; ext z
        by_cases hz : 1 ≤ z
        · simp [Set.indicator_of_mem, show z ∈ Ici (1 : ℝ) from hz, show z ∈ Ioi (0 : ℝ) by change 0 < z; linarith]
        · by_cases hz0 : 0 < z
          · simp [Set.indicator_of_mem, Set.indicator_of_notMem, show z ∉ Ici (1 : ℝ) from hz, show z ∈ Ioi (0 : ℝ) from hz0]
          · simp [Set.indicator_of_notMem, show z ∉ Ici (1 : ℝ) from hz, show z ∉ Ioi (0 : ℝ) from hz0]
      have hInd_int : IntegrableOn (fun z : ℝ => (Ici (1 : ℝ)).indicator (fun z => θ * (z * pi0 π z)) z) (Ioi 0) volume := by
        have h1 : IntegrableOn (fun z : ℝ => θ * (z * pi0 π z)) (Ici 1) volume :=
          IntegrableOn.congr_set_ae (((tail_int_of_root_zero X hX 0 π hπ hb).1).const_mul θ) Ioi_ae_eq_Ici.symm
        exact (h1.integrable_indicator measurableSet_Ici).integrableOn
      have hAdd : (∫ z in Ioi (0 : ℝ), (Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z ∂volume) +
          (∫ z in Ioi (0 : ℝ), (Ici (1 : ℝ)).indicator (fun z => θ * (z * pi0 π z)) z ∂volume) =
          ∫ z in Ioi (0 : ℝ), ((Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z +
            (Ici (1 : ℝ)).indicator (fun z => θ * (z * pi0 π z)) z) ∂volume :=
        (integral_add (jump_int X π hπ hθ) hInd_int).symm
      have hEq_f : (∫ z in Ioi (0 : ℝ), θ * (E z * pi0 π z) ∂volume) =
          ∫ z in Ioi (0 : ℝ), ((Real.exp (-θ * z) - 1 + θ * z * (Ioo (0 : ℝ) 1).indicator 1 z) * pi0 π z +
            (Ici (1 : ℝ)).indicator (fun z => θ * (z * pi0 π z)) z) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        have hzp : 0 < z := mem_Ioi.mp hz
        dsimp only [E]; rw [if_neg (lt_irrefl 0)]
        by_cases h1 : z < 1
        · rw [Set.indicator_of_mem (show z ∈ Ioo (0 : ℝ) 1 from ⟨hzp, h1⟩), Pi.one_apply, mul_one,
            Set.indicator_of_notMem (show z ∉ Ici (1 : ℝ) from not_le_of_gt h1), add_zero]
          field_simp [hθp.ne']; ring
        · have hge : 1 ≤ z := le_of_not_gt h1
          rw [Set.indicator_of_notMem (fun hm : z ∈ Ioo (0 : ℝ) 1 => h1 hm.2), mul_zero, add_zero,
            Set.indicator_of_mem (show z ∈ Ici (1 : ℝ) from hge)]
          field_simp [hθp.ne']; ring
      rw [hTail, hAdd, ← hEq_f]
    have h1 := psi_eq_pos X π hπ θ
    simp only [sub_zero]
    rw [show θ * (X.c - ∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume + X.σ ^ 2 / 2 * θ +
        ∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume) =
      θ * (X.c - ∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume + X.σ ^ 2 / 2 * θ) +
        θ * (∫ z in Ioi (0 : ℝ), E z * pi0 π z ∂volume) by ring, hAlg]
    linarith

end LevyFacts

end Lemma23Helpers

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b) :
    ∃ η : ℝ, ∃ k : ℝ → ℝ,
      Kyprianou.Ch05.IsKilledLaplaceTriplet η (X.σ^2/2)
        (volume.withDensity (fun x : ℝ =>
          if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0)) k ∧
      ContinuousOn k (Ici 0) ∧
      (∀ θ : ℝ, 0 ≤ θ → (θ-b)*k θ = X.ψ θ - q) ∧
      (0 < b → η = q/b) ∧
      (b = 0 → Tendsto (fun θ : ℝ => X.ψ θ / θ) (𝓝[>] 0) (𝓝 η)) ∧
      (Tendsto (fun θ : ℝ => k θ / θ) atTop (𝓝 (X.σ^2/2))) ∧
      (∀ x > (0 : ℝ), IntegrableOn (KRS2010.ladderDensity π b) (Ioi x) ∧
        KRS2010.tail (KRS2010.ladderDensity π b) x =
          Real.exp (b*x) * ∫ y in Ioi x, Real.exp (-b*y) * KRS2010.tail π y) ∧
      (AntitoneOn π (Ioi 0) → AntitoneOn (KRS2010.ladderDensity π b) (Ioi 0)) := by
  let η : ℝ := if 0 < b then q / b else X.c - ∫ z in Ioi (1 : ℝ), z * pi0 π z ∂volume
  have hη_nn : 0 ≤ η := by
    dsimp only [η]; split_ifs with hbp
    · exact div_nonneg hq hbp.le
    · exact (tail_int_of_root_zero X hX q π hπ (le_antisymm (le_of_not_gt hbp) hb.1.1 ▸ hb)).2.2
  let νlad : Measure ℝ := volume.withDensity fun x : ℝ =>
    if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0
  let k : ℝ → ℝ := fun θ => η + (X.σ ^ 2 / 2) * θ +
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νlad
  have hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet η (X.σ ^ 2 / 2) νlad k := by
    refine ⟨hη_nn, by positivity, ?_, ladderDensity_min_lt X hX q π hπ b hb, fun _ _ => rfl⟩
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun x hx => by
        rw [if_neg (not_lt_of_ge (mem_Iic.mp hx))]]
    simp
  refine ⟨η, k, hTriplet,
    Kyprianou.Ch05.killedLaplaceExponent_continuousOn η (X.σ ^ 2 / 2) νlad k hTriplet,
    fun θ hθ => ladderDensity_wh X hX q π hπ b hb hθ,
    fun hbp => if_pos hbp,
    fun hb0 => by
      dsimp only [η]; rw [if_neg (by linarith)]
      exact (tail_int_of_root_zero X hX q π hπ (hb0 ▸ hb)).2.1,
    Kyprianou.Ch05.killedLaplaceExponentSlopeLimitV1 η (X.σ ^ 2 / 2) νlad k hTriplet,
    fun x hx => ladderDensity_tail_conj7 X hX q π hπ b hb hx,
    fun hAnti x hx y hy hxy => ?_⟩
  have hInt : ∀ u > (0 : ℝ), IntegrableOn (fun s : ℝ => Real.exp (-b * s) * π (u + s)) (Ioi 0) volume :=
    fun u hu => (ladderDensity_integrable_slice X π hπ hb.1.1 hu).congr_fun
      (fun s hs => by dsimp only [pi0]; rw [if_pos (add_pos hu (mem_Ioi.mp hs))]) measurableSet_Ioi
  exact setIntegral_mono_on (hInt y hy) (hInt x hx) measurableSet_Ioi fun s hs =>
    mul_le_mul_of_nonneg_left (hAnti (add_pos hx (mem_Ioi.mp hs)) (add_pos hy (mem_Ioi.mp hs)) (by linarith))
      (Real.exp_pos _).le
