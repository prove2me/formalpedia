-- Prove2me | solution 1 for KRS2010.theorem13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @doctosil
-- created : 2026-12-19T16:36:29.377575+00:00
-- url     : https://prove2.me/submissions/fcd9f08a-c5ad-4816-888b-096a4b445246
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
import Theorems.hex_28.hex_8b.Thm_KRS2010_theorem21

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

section Theorem13Helpers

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

private lemma pi0_nonneg {ν : Measure ℝ} {π : ℝ → ℝ} (hπ : KRS2010.LevyDensity ν π) (z : ℝ) :
    0 ≤ pi0 π z := by
  dsimp only [pi0]; split_ifs with hz; exact hπ.2.1 z hz; exact le_rfl

private lemma lintegral_shift_Ioi (f : ℝ → ℝ≥0∞) (x : ℝ) :
    (∫⁻ s in Ioi (0 : ℝ), f (x + s) ∂volume) = ∫⁻ y in Ioi x, f y ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h := lintegral_add_left_eq_self (μ := volume) (g := x) (f := (Ioi x).indicator f)
  rw [← h]; congr 1; ext s
  by_cases hs : 0 < s
  · simp [Set.indicator_of_mem, show s ∈ Ioi (0 : ℝ) from hs, show x + s ∈ Ioi x by change x < x + s; linarith]
  · simp [Set.indicator_of_notMem, show s ∉ Ioi (0 : ℝ) from hs, show x + s ∉ Ioi x by change ¬ x < x + s; linarith]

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

private lemma exists_largest_root
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π) :
    ∃ b : ℝ, KRS2010.root X.ψ q b := by
  have hψ0 : X.ψ 0 = 0 := by dsimp only [SpectrallyNegativeLevy.ψ, laplaceExponent]; simp
  have hψ_cont := psi_continuousOn X π hπ
  have hψ_atTop := psi_tendsto_atTop X hX π hπ
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ X.ψ r = q}
  obtain ⟨M, hM⟩ := (hψ_atTop.eventually (Filter.eventually_gt_atTop q)).exists_forall_of_atTop
  have hM0_nn : 0 ≤ max M 0 := le_max_right _ _
  have hM0 : ∀ θ : ℝ, max M 0 ≤ θ → q < X.ψ θ := fun θ hθ => hM θ (le_trans (le_max_left _ _) hθ)
  have hS_ne : S.Nonempty := by
    have hmem : q ∈ Icc (X.ψ 0) (X.ψ (max M 0)) := ⟨by rw [hψ0]; exact hq.le, (hM0 (max M 0) le_rfl).le⟩
    obtain ⟨r, hr, hψr⟩ := intermediate_value_Icc hM0_nn (hψ_cont.mono fun u hu => hu.1) hmem
    exact ⟨r, hr.1, hψr⟩
  have hS_bdd : BddAbove S := ⟨max M 0, fun r hr => by
    by_contra hgt; exact not_lt_of_ge hr.2.le (hM0 r (le_of_not_ge hgt))⟩
  have hS_closed : IsClosed S :=
    hψ_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  exact ⟨sSup S, hS_closed.csSup_mem hS_ne hS_bdd, fun r hr => le_csSup hS_bdd hr⟩

private lemma tail_logConvexPositive
    (X : SpectrallyNegativeLevy P 𝓕) (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π) :
    KRS2010.LogConvexPositive (KRS2010.tail π) := by
  rcases hlc with hzero | ⟨hpos, hconv⟩
  · left; intro x hx
    dsimp only [KRS2010.tail]
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy => hzero y (lt_trans hx (mem_Ioi.mp hy))]
    simp
  · right
    have hTail_shift : ∀ x > (0 : ℝ),
        ENNReal.ofReal (KRS2010.tail π x) = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (pi0 π (x + s)) ∂volume := fun x hx => by
      dsimp only [KRS2010.tail]
      have hcongr : (∫ y in Ioi x, π y ∂volume) = ∫ y in Ioi x, pi0 π y ∂volume :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy =>
          show π y = pi0 π y from (if_pos (lt_trans hx (mem_Ioi.mp hy))).symm
      rw [hcongr, ofReal_integral_eq_lintegral_ofReal (pi0_tail_int X π hπ hx)
        (Filter.Eventually.of_forall (pi0_nonneg hπ)),
        ← lintegral_shift_Ioi (fun y => ENNReal.ofReal (pi0 π y)) x]
    have hTail_pos : ∀ x > (0 : ℝ), 0 < KRS2010.tail π x := fun x hx => by
      dsimp only [KRS2010.tail]
      have hInt : IntegrableOn π (Ioi x) volume :=
        (pi0_tail_int X π hπ hx).congr_fun
          (fun y hy => show pi0 π y = π y from if_pos (lt_trans hx (mem_Ioi.mp hy))) measurableSet_Ioi
      refine (integral_pos_iff_support_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact (hpos y (lt_trans hx (mem_Ioi.mp hy))).le)
        hInt).mpr ?_
      rw [Measure.restrict_apply' measurableSet_Ioi]
      have hSub : Ioi x ⊆ Function.support π ∩ Ioi x := fun y hy => ⟨(hpos y (lt_trans hx (mem_Ioi.mp hy))).ne', hy⟩
      refine lt_of_lt_of_le ?_ (measure_mono hSub)
      rw [Real.volume_Ioi]; simp
    refine ⟨hTail_pos, convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simp
    · by_cases hb0 : b = 0
      · subst hb0; have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hz_pos : 0 < a * x + b * y := add_pos (mul_pos hap hx) (mul_pos hbp hy)
        have hpq : Real.HolderConjugate (1 / a) (1 / b) :=
          Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hap]; linarith, by field_simp [hap.ne', hbp.ne']; linarith⟩
        let f : ℝ → ℝ≥0∞ := fun s => (ENNReal.ofReal (pi0 π (x + s))) ^ a
        let g : ℝ → ℝ≥0∞ := fun s => (ENNReal.ofReal (pi0 π (y + s))) ^ b
        have hf_m : Measurable f := (ENNReal.measurable_ofReal.comp (hπ.1.comp (measurable_const.add measurable_id))).pow_const a
        have hg_m : Measurable g := (ENNReal.measurable_ofReal.comp (hπ.1.comp (measurable_const.add measurable_id))).pow_const b
        have hPt : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (pi0 π (a * x + b * y + s)) ≤ f s * g s := fun s hs => by
          have hsp : 0 < s := mem_Ioi.mp hs
          have hxs : 0 < x + s := add_pos hx hsp
          have hys : 0 < y + s := add_pos hy hsp
          have hzs : 0 < a * x + b * y + s := add_pos hz_pos hsp
          have hComb : a * (x + s) + b * (y + s) = a * x + b * y + s := by linear_combination s * hab
          have hConv_s := hconv.2 hxs hys ha hb hab
          dsimp only [smul_eq_mul] at hConv_s
          rw [hComb] at hConv_s
          have hExp := Real.exp_le_exp.mpr hConv_s
          rw [Real.exp_log (hpos _ hzs), Real.exp_add,
            show a * Real.log (π (x + s)) = Real.log (π (x + s)) * a by ring,
            show b * Real.log (π (y + s)) = Real.log (π (y + s)) * b by ring,
            ← Real.rpow_def_of_pos (hpos _ hxs), ← Real.rpow_def_of_pos (hpos _ hys)] at hExp
          dsimp only [f, g, pi0]
          rw [if_pos hzs, if_pos hxs, if_pos hys,
            ENNReal.ofReal_rpow_of_pos (hpos _ hxs), ENNReal.ofReal_rpow_of_pos (hpos _ hys),
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hpos _ hxs) _).le]
          exact ENNReal.ofReal_le_ofReal hExp
        have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi (0 : ℝ))) hpq hf_m.aemeasurable hg_m.aemeasurable
        have hPow_f : (∫⁻ s in Ioi (0 : ℝ), f s ^ (1 / a) ∂volume) ^ (1 / (1 / a)) =
            (ENNReal.ofReal (KRS2010.tail π x)) ^ a := by
          have hf1 : ∀ s, f s ^ (1 / a) = ENNReal.ofReal (pi0 π (x + s)) := fun s => by
            dsimp only [f]; rw [← ENNReal.rpow_mul, mul_one_div_cancel hap.ne', ENNReal.rpow_one]
          simp_rw [hf1, one_div_one_div, hTail_shift x hx]
        have hPow_g : (∫⁻ s in Ioi (0 : ℝ), g s ^ (1 / b) ∂volume) ^ (1 / (1 / b)) =
            (ENNReal.ofReal (KRS2010.tail π y)) ^ b := by
          have hg1 : ∀ s, g s ^ (1 / b) = ENNReal.ofReal (pi0 π (y + s)) := fun s => by
            dsimp only [g]; rw [← ENNReal.rpow_mul, mul_one_div_cancel hbp.ne', ENNReal.rpow_one]
          simp_rw [hg1, one_div_one_div, hTail_shift y hy]
        have hIneq : ENNReal.ofReal (KRS2010.tail π (a * x + b * y)) ≤
            ENNReal.ofReal ((KRS2010.tail π x) ^ a * (KRS2010.tail π y) ^ b) := by
          rw [hTail_shift _ hz_pos]
          calc (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (pi0 π (a * x + b * y + s)) ∂volume)
              ≤ ∫⁻ s in Ioi (0 : ℝ), f s * g s ∂volume :=
                lintegral_mono_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hPt s hs)
            _ ≤ (∫⁻ s in Ioi (0 : ℝ), f s ^ (1 / a) ∂volume) ^ (1 / (1 / a)) *
                  (∫⁻ s in Ioi (0 : ℝ), g s ^ (1 / b) ∂volume) ^ (1 / (1 / b)) := hHolder
            _ = (ENNReal.ofReal (KRS2010.tail π x)) ^ a * (ENNReal.ofReal (KRS2010.tail π y)) ^ b := by
                rw [hPow_f, hPow_g]
            _ = ENNReal.ofReal ((KRS2010.tail π x) ^ a * (KRS2010.tail π y) ^ b) := by
                rw [ENNReal.ofReal_rpow_of_pos (hTail_pos x hx),
                  ENNReal.ofReal_rpow_of_pos (hTail_pos y hy),
                  ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hTail_pos x hx) _).le]
        have hReal := (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (Real.rpow_pos_of_pos (hTail_pos x hx) _).le
            (Real.rpow_pos_of_pos (hTail_pos y hy) _).le)).mp hIneq
        have hLog := Real.log_le_log (hTail_pos _ hz_pos) hReal
        rw [Real.log_mul (Real.rpow_pos_of_pos (hTail_pos x hx) _).ne'
            (Real.rpow_pos_of_pos (hTail_pos y hy) _).ne',
          Real.log_rpow (hTail_pos x hx), Real.log_rpow (hTail_pos y hy)] at hLog
        simpa [smul_eq_mul] using hLog

end Theorem13Helpers

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π) :
    IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) W ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) (deriv W) ∧
      (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0)) := by
  obtain ⟨b, hb⟩ := exists_largest_root X hX q hq π hπ
  have htail : KRS2010.LogConvexPositive (KRS2010.tail π) :=
    tail_logConvexPositive X π hπ hlc
  have h21 := KRS2010.theorem21 X hX q hq.le W hW π hπ b hb htail
  exact (h21.2.2 (Or.inr hq) hlc).2.2.2
