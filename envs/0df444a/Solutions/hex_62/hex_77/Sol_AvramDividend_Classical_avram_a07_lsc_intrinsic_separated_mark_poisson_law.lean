-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_intrinsic_separated_mark_poisson_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:11:04.31992+00:00
-- url     : https://prove2.me/submissions/f15c07f4-6a06-44c2-af85-c99663eb8aeb

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_f6.hex_33.Thm_AvramDividend_Classical_avram_wave4_04a_actual_intrinsic_jump_measure_rectangle_encard
import Theorems.hex_d9.hex_c5.Thm_AvramDividend_Classical_avram_p2_f_weighted_original_intrinsic_rectangle_measurable
import Theorems.hex_0d.hex_44.Thm_AvramDividend_Classical_avram_ja34_original_all_negative_borel_expected_count_exact
import Theorems.hex_3a.hex_5c.Thm_AvramDividend_Classical_avram_p2_e_compensator_finite_nu_count_ae_finite
import Theorems.hex_81.hex_46.Thm_AvramDividend_Classical_avram_p2_e_compensator_intrinsic_rectangle_count_measurable
import Theorems.hex_e5.hex_b8.Thm_AvramDividend_Classical_avram_a25_prob_twojump_le_half_second_factorial_mean_20261115
import Theorems.hex_0a.hex_13.Thm_AvramDividend_Classical_avram_p4_f2_original_band_count_factorial_moment_exact
import Theorems.hex_90.hex_19.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_negative_band_rate_finite_n
import Theorems.hex_0a.hex_ab.Thm_AvramDividend_Classical_avram_a127_integer_count_nonvoid_probability_first_second_factorial_moment_bounds_20261114
import Mathlib.Probability.Process.Filtration
import Theorems.hex_8f.hex_1d.Thm_AvramDividend_Classical_avram_a20_original_borel_window_finite_marked_times_card
import Theorems.hex_f6.hex_79.Thm_AvramDividend_Classical_avram_a27_original_finite_marked_support_grid_mismatch_forces_double_source_cell_20261116
import Theorems.hex_37.hex_ab.Thm_AvramDividend_Classical_avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
import Theorems.hex_5c.hex_b1.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_intrinsic_marked_count_measurable
import Theorems.hex_83.hex_97.Thm_AvramDividend_Classical_avram_a26_quadratic_uniform_cell_collision_budget_vanishes_20261116
import Theorems.hex_d8.hex_78.Thm_AvramDividend_Classical_avram_a07_lsc_occupied_grid_binomial_all_activity
import Theorems.hex_66.hex_a2.Thm_AvramDividend_Classical_avram_a26_original_physical_occupied_grid_count_measurable_20261116
import Theorems.hex_70.hex_3e.Thm_AvramDividend_Classical_avram_a26_source_count_coupling_implies_singleton_law_limit_20261116
import Theorems.hex_73.hex_33.Thm_AvramDividend_Classical_avram_a26_finite_ENNReal_tendsto_from_real_cast_20261116
import Theorems.hex_a0.hex_b3.Thm_AvramDividend_Classical_avram_a25_binomial_cell_limit_identifies_poisson_singletons_20261115
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

private theorem a07_nat_count
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    ∃ K : Ω → ℕ,
      Measurable K ∧
      ∀ᵐ ω ∂P, (K ω : ℝ) = (N ω).toReal := by
  let N : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc 0 T ×ˢ B)
  change ∃ K : Ω → ℕ, Measurable K ∧
      ∀ᵐ ω ∂P, (K ω : ℝ) = (N ω).toReal
  let K : Ω → ℕ := fun ω => Nat.floor (N ω).toReal
  have hMeas : Measurable N := by
    simpa only [N, zero_add] using
      (avram_p2_f_weighted_original_intrinsic_rectangle_measurable X 0 T B hB)
  have hFin : ∀ᵐ ω ∂P, N ω < ⊤ := by
    apply avram_p2_e_compensator_finite_nu_count_ae_finite
      X 0 T (show (0 : ℝ≥0) ≤ T from zero_le) B hB hν
    simpa only [tsub_zero, N] using
      (avram_ja34_original_all_negative_borel_expected_count_exact X T B hB hNeg)
  refine ⟨K, hMeas.ennreal_toReal.nat_floor, ?_⟩
  filter_upwards [hFin] with ω hω
  let S : Set ℝ≥0 := {u : ℝ≥0 |
    0 < u ∧ (0 : ℝ≥0) < u ∧ u ≤ T ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B}
  have hCount : N ω = (S.encard : ℝ≥0∞) := by
    simpa only [N, S] using
      (avram_wave4_04a_actual_intrinsic_jump_measure_rectangle_encard X ω 0 T B hB)
  have hSetFin : S.Finite := by
    apply Set.encard_lt_top_iff.mp
    have hE : (S.encard : ℝ≥0∞) < ⊤ := by
      simpa only [hCount] using hω
    exact_mod_cast hE
  obtain ⟨n, hn⟩ := hSetFin.exists_encard_eq_coe
  have hN : N ω = (n : ℝ≥0∞) := by
    rw [hCount, hn]
    simp
  change ((Nat.floor (N ω).toReal : ℕ) : ℝ) = (N ω).toReal
  rw [hN]
  simp only [ENNReal.toReal_natCast, Nat.floor_natCast]

private theorem a07_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B)
    (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    Integrable (fun ω => (N ω).toReal) P ∧
      (∫ ω, (N ω).toReal ∂P) =
        ((T : ℝ≥0∞) * X.ν B).toReal := by
  let N : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc 0 T ×ˢ B)
  change Integrable (fun ω => (N ω).toReal) P ∧
    (∫ ω, (N ω).toReal ∂P) =
      ((T : ℝ≥0∞) * X.ν B).toReal
  have hMeas : Measurable N :=
    avram_p2_e_compensator_intrinsic_rectangle_count_measurable
      X 0 T zero_le B hB
  have hRate : (∫⁻ ω, N ω ∂P) =
      (T : ℝ≥0∞) * X.ν B := by
    simpa [N] using avram_ja34_original_all_negative_borel_expected_count_exact
      X T B hB hNeg
  have hNu : X.ν B ≠ ⊤ := ne_of_lt hν
  have hRateFin : ((T : ℝ≥0∞) * X.ν B) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hNu
  have hLin : (∫⁻ ω, N ω ∂P) ≠ ⊤ := by
    rw [hRate]
    exact hRateFin
  have hInt : Integrable (fun ω => (N ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable hLin
  have hAe : ∀ᵐ ω ∂P, N ω < ⊤ := ae_lt_top hMeas hLin
  have hRealMean :
      (∫ ω, (N ω).toReal ∂P) = (∫⁻ ω, N ω ∂P).toReal :=
    integral_toReal hMeas.aemeasurable hAe
  exact ⟨hInt, hRealMean.trans (congrArg ENNReal.toReal hRate)⟩

private theorem a07_band_moments
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) (hν : X.ν B < ⊤) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    let r : ℝ := ((T : ℝ≥0∞) * X.ν B).toReal
    let R : ℝ := ((T : ℝ≥0∞) * X.ν (Iic (-(1 / ((j : ℝ) + 1))))).toReal
    ∃ K : Ω → ℕ, Measurable K ∧
      (∀ᵐ ω ∂P, N ω = (K ω : ℝ≥0∞)) ∧
      (r - R ^ 2 ≤ 1 - (P {ω | N ω = 0}).toReal ∧
        1 - (P {ω | N ω = 0}).toReal ≤ r) ∧
      (P {ω | (2 : ℝ) ≤ (N ω).toReal}).toReal ≤ R ^ 2 / 2 := by
  intro N r R
  let : IsProbabilityMeasure P := X.isProbability
  let C : Set ℝ := Iic (-(1 / ((j : ℝ) + 1)))
  let M : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc 0 T ×ˢ C)
  have hC : MeasurableSet C := measurableSet_Iic
  have hCN : C ⊆ Iio (0 : ℝ) := fun y hy =>
    lt_of_le_of_lt (show y ≤ -(1 / ((j : ℝ) + 1)) from hy)
      (neg_lt_zero.mpr (by positivity))
  have hNeg : B ⊆ Iio (0 : ℝ) := hSep.trans hCN
  have hCν : X.ν C < ⊤ :=
    avram_p2_e_compensator_original_negative_band_rate_finite_n X j
  obtain ⟨K,hK,hEq⟩ := a07_nat_count X T B hB hNeg hν
  obtain ⟨J,hJ,hJEq⟩ := a07_nat_count X T C hC hCN hCν
  have hm : Measurable N := avram_p2_e_compensator_intrinsic_rectangle_count_measurable
    X 0 T zero_le B hB
  have hMm : Measurable M := avram_p2_e_compensator_intrinsic_rectangle_count_measurable
    X 0 T zero_le C hC
  have hRate : (∫⁻ ω, N ω ∂P) = (T : ℝ≥0∞) * X.ν B := by
    simpa [N] using avram_ja34_original_all_negative_borel_expected_count_exact X T B hB hNeg
  have hRateM : (∫⁻ ω, M ω ∂P) = (T : ℝ≥0∞) * X.ν C := by
    simpa [M] using avram_ja34_original_all_negative_borel_expected_count_exact X T C hC hCN
  have hLin : (∫⁻ ω, N ω ∂P) ≠ ⊤ := by
    rw [hRate]
    exact ENNReal.mul_ne_top (by simp) (ne_of_lt hν)
  have hLinM : (∫⁻ ω, M ω ∂P) ≠ ⊤ := by
    rw [hRateM]
    exact ENNReal.mul_ne_top (by simp) (ne_of_lt hCν)
  have hFin := ae_lt_top hm hLin
  have hFinM := ae_lt_top hMm hLinM
  have hCast : ∀ᵐ ω ∂P, N ω = (K ω : ℝ≥0∞) := by
    filter_upwards [hFin,hEq] with ω hf he
    calc
      N ω = ENNReal.ofReal (N ω).toReal := (ENNReal.ofReal_toReal (ne_of_lt hf)).symm
      _ = (K ω : ℝ≥0∞) := by rw [← he]; simp
  have hFact := avram_p4_f2_original_band_count_factorial_moment_exact X T j
  have hF : Integrable (fun ω => (M ω).toReal * ((M ω).toReal-1)) P ∧
      (∫ ω, (M ω).toReal * ((M ω).toReal-1) ∂P) = R^2 := hFact
  have hPoly : ∀ᵐ ω ∂P, (K ω : ℝ) * ((K ω : ℝ)-1) ≤
      (M ω).toReal * ((M ω).toReal-1) := by
    filter_upwards [hEq,hJEq,hFinM] with ω he hj hf
    have hle : N ω ≤ M ω := measure_mono (Set.prod_mono Subset.rfl hSep)
    have hle' : (K ω : ℝ) ≤ (J ω : ℝ) := by
      rw [he,hj]
      exact ENNReal.toReal_mono (ne_of_lt hf) hle
    have hK0 : 0 ≤ (K ω : ℝ) := by positivity
    have hJ0 : 0 ≤ (J ω : ℝ) := by positivity
    rw [← hj]
    by_cases hk : K ω = 0
    · simp [hk]
      by_cases hj0 : J ω = 0
      · simp [hj0]
      · have hj1 : (1 : ℝ) ≤ J ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
        exact mul_nonneg hJ0 (sub_nonneg.mpr hj1)
    · have hk1 : (1 : ℝ) ≤ K ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      exact mul_le_mul hle' (sub_le_sub_right hle' 1) (sub_nonneg.mpr hk1) hJ0
  have hNonneg (ω : Ω) : 0 ≤ (K ω : ℝ) * ((K ω : ℝ)-1) := by
    by_cases hk : K ω = 0
    · simp [hk]
    · have h : (1 : ℝ) ≤ K ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hMeas : Measurable (fun ω => (K ω : ℝ) * ((K ω : ℝ)-1)) := by
    fun_prop
  have hiFact : Integrable (fun ω => (K ω : ℝ) * ((K ω : ℝ)-1)) P :=
    hF.1.mono' hMeas.aestronglyMeasurable (by
      filter_upwards [hPoly] with ω hω
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hNonneg ω)] using hω)
  have hFactBound : (∫ ω, (K ω : ℝ) * ((K ω : ℝ)-1) ∂P) ≤ R^2 :=
    (integral_mono_ae hiFact hF.1 hPoly).trans_eq hF.2
  have hFirst := a07_mean X T B hB hNeg hν
  have hi : Integrable (fun ω => (K ω : ℝ)) P := hFirst.1.congr (by filter_upwards [hEq] with ω he; exact he.symm)
  have hMean : (∫ ω, (K ω : ℝ) ∂P) = r :=
    (integral_congr_ae hEq).trans hFirst.2
  have hpoly : (fun ω => (K ω : ℝ)^2) =
      (fun ω => (K ω : ℝ)*((K ω : ℝ)-1)+(K ω : ℝ)) := by
    funext ω
    ring
  have hs : Integrable (fun ω => (K ω : ℝ)^2) P := by
    rw [hpoly]
    exact hiFact.add hi
  have hSecond : (∫ ω, (K ω : ℝ)^2 ∂P) ≤ R^2+r := by
    rw [hpoly, integral_add hiFact hi,hMean]
    exact add_le_add_left hFactBound _
  have hVoid : {ω | N ω = 0} =ᵐ[P] {ω | K ω = 0} := by
    filter_upwards [hCast] with ω he
    apply propext
    change (N ω = 0) ↔ K ω = 0
    rw [he]
    simp
  have hBounds := avram_a127_integer_count_nonvoid_probability_first_second_factorial_moment_bounds_20261114
    K hK hi hs
  dsimp only at hBounds
  rw [hMean] at hBounds
  refine ⟨K,hK,hCast,?_,?_⟩
  · rw [measure_congr hVoid]
    constructor <;> linarith [hBounds.1,hBounds.2,hSecond]
  · have hEvt : {ω : Ω | 2 ≤ K ω} =ᵐ[P] {ω | (2 : ℝ) ≤ (N ω).toReal} := by
      filter_upwards [hEq] with ω he
      apply propext
      change 2 ≤ K ω ↔ (2 : ℝ) ≤ (N ω).toReal
      rw [← he]
      exact_mod_cast (Iff.rfl : 2 ≤ K ω ↔ 2 ≤ K ω)
    rw [← measure_congr hEvt]
    exact (avram_a25_prob_twojump_le_half_second_factorial_mean_20261115
      P K hK hiFact).trans (by linarith)

private theorem a07_finite_times
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤) :
    ∀ᵐ ω ∂P, ({u : ℝ≥0 |
      0 < u ∧ u ≤ T ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B}).Finite := by
  let N : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc 0 T ×ˢ B)
  have hFin : ∀ᵐ ω ∂P, N ω < ⊤ := by
    apply avram_p2_e_compensator_finite_nu_count_ae_finite
      X 0 T (show (0 : ℝ≥0) ≤ T from zero_le) B hB hν
    simpa only [tsub_zero, N] using
      (avram_ja34_original_all_negative_borel_expected_count_exact X T B hB hNeg)
  filter_upwards [hFin] with ω hω
  let R : Set ℝ≥0 := {u : ℝ≥0 |
    0 < u ∧ (0 : ℝ≥0) < u ∧ u ≤ T ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B}
  have hCount : N ω = R.encard := by
    simpa only [R, N] using
      (avram_wave4_04a_actual_intrinsic_jump_measure_rectangle_encard
        X ω 0 T B hB)
  have hRawFinite : R.Finite := by
    apply Set.encard_lt_top_iff.mp
    have hE : (R.encard : ℝ≥0∞) < ⊤ := by
      rw [← hCount]
      exact hω
    exact_mod_cast hE
  have hEq : R = {u : ℝ≥0 |
      0 < u ∧ u ≤ T ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B} := by
    ext u
    simp only [R, Set.mem_setOf_eq]
    tauto
  simpa only [hEq] using hRawFinite

private theorem a07_support
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    ∀ᵐ ω ∂P,
      ∃ S : Finset ℝ≥0,
        (∀ u : ℝ≥0, u ∈ S ↔
          0 < u ∧ u ≤ T ∧
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B) ∧
        K ω = S.card := by
  classical
  have hSupport :=
    a07_finite_times
      X T B hB hNeg hν
  filter_upwards [hSupport, hCount] with ω hS hCountω
  let S : Finset ℝ≥0 := hS.toFinset
  refine ⟨S, ?_, ?_⟩
  · intro u
    simp [S]
  · have hFilter : (hS.toFinset.filter
        (fun u : ℝ≥0 => 0 < u ∧ u ≤ T)) = hS.toFinset := by
      ext u
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      constructor
      · exact And.left
      · intro h
        exact ⟨h, ⟨h.1, h.2.1⟩⟩
    have hCard := avram_a20_original_borel_window_finite_marked_times_card
      X ω T B hB 0 T (by exact bot_le) (le_refl _) hS
    have hToReal := congrArg ENNReal.toReal hCard
    have hResult : (K ω : ℝ) = (S.card : ℝ) := by
      rw [hCountω]
      simpa only [hFilter, S, ENNReal.toReal_natCast] using hToReal
    exact_mod_cast hResult

private theorem a07_mismatch
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
      K ω ≠ Z n ω →
      ∃ i ∈ Finset.range n,
        (2 : ℝ) ≤
          (NX ω (Ioc ((i : ℝ≥0) * δ n)
            (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal := by
  classical
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun n ω =>
    ((Finset.range n).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
  change ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
    K ω ≠ Z n ω →
    ∃ i ∈ Finset.range n,
      (2 : ℝ) ≤ (NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal
  filter_upwards [
    a07_support
      X T B hB hNeg hν K hK hCount] with ω hω
  obtain ⟨S, hS, hKω⟩ := hω
  intro n hn hDiff
  have hSource :=
    avram_a27_original_finite_marked_support_grid_mismatch_forces_double_source_cell_20261116
      X ω T B hB S hS n hn
  dsimp only at hSource
  apply hSource
  simpa only [hKω, NX, δ, Z] using hDiff

private theorem a07_shift_collision
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (s T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let r : ℝ := ((T : ℝ)*L)
    (P {ω | (2 : ℝ) ≤ (NX ω (Ioc s (s + T) ×ˢ B)).toReal}).toReal ≤
      r ^ 2 / 2 := by
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let A : Set ℝ≥0∞ := {z | (2 : ℝ) ≤ z.toReal}
  have hA : MeasurableSet A := by
    change MeasurableSet (ENNReal.toReal ⁻¹' Ici (2 : ℝ))
    exact ENNReal.measurable_toReal measurableSet_Ici
  have hShift :
      Measurable (fun ω : Ω => NX ω (Ioc s (s + T) ×ˢ B)) := by
    simpa only [NX] using
      (avram_p2_e_compensator_original_intrinsic_marked_count_measurable
        X s (s + T) (show s ≤ s + T from le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ T from zero_le)) B hB)
  have hOrigin :
      Measurable (fun ω : Ω => NX ω (Ioc 0 T ×ˢ B)) := by
    simpa only [NX] using
      (avram_p2_e_compensator_original_intrinsic_marked_count_measurable
        X 0 T (show (0 : ℝ≥0) ≤ T from zero_le) B hB)
  have hLaw :
      Measure.map (fun ω : Ω => NX ω (Ioc s (s + T) ×ˢ B)) P =
      Measure.map (fun ω : Ω => NX ω (Ioc 0 T ×ˢ B)) P :=
    avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
      X NX (by intro ω; rfl) s T B hB
  have hSame :
      (P {ω | (2 : ℝ) ≤ (NX ω (Ioc s (s + T) ×ˢ B)).toReal}).toReal =
      (P {ω | (2 : ℝ) ≤ (NX ω (Ioc 0 T ×ˢ B)).toReal}).toReal := by
    change (P ((fun ω => NX ω (Ioc s (s + T) ×ˢ B)) ⁻¹' A)).toReal =
      (P ((fun ω => NX ω (Ioc 0 T ×ˢ B)) ⁻¹' A)).toReal
    rw [← Measure.map_apply hShift hA, ← Measure.map_apply hOrigin hA, hLaw]
  have hBound := hCollision T
  have hBound' :
      (P {ω | (2 : ℝ) ≤ (NX ω (Ioc 0 T ×ˢ B)).toReal}).toReal ≤
        (((T : ℝ)*L)) ^ 2 / 2 := by
    simpa only [NX] using hBound
  exact hSame.le.trans hBound'

private theorem a07_union_collision
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ≥0) (n : ℕ) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let E : ℕ → Set Ω := fun i =>
      {ω | (2 : ℝ) ≤
        (NX ω (Ioc ((i : ℝ≥0) * δ)
          ((i : ℝ≥0) * δ + δ) ×ˢ B)).toReal}
    (P (⋃ i ∈ Finset.range n, E i)).toReal ≤
      (n : ℝ) * (((δ : ℝ)*L) ^ 2 / 2) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let E : ℕ → Set Ω := fun i =>
    {ω | (2 : ℝ) ≤
      (NX ω (Ioc ((i : ℝ≥0) * δ)
        ((i : ℝ≥0) * δ + δ) ×ˢ B)).toReal}
  let r : ℝ := ((δ : ℝ)*L)
  change (P (⋃ i ∈ Finset.range n, E i)).toReal ≤
    (n : ℝ) * (r ^ 2 / 2)
  have hCell (i : ℕ) : (P (E i)).toReal ≤ r ^ 2 / 2 := by
    simpa only [E, NX, r] using
      (a07_shift_collision
        X ((i : ℝ≥0) * δ) δ B hB hNeg hν L hCollision)
  have hCellENN (i : ℕ) :
      P (E i) ≤ ENNReal.ofReal (r ^ 2 / 2) := by
    have hFin : P (E i) ≠ ⊤ := measure_ne_top P (E i)
    rw [← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal (hCell i)
  have hUnion : P (⋃ i ∈ Finset.range n, E i) ≤
      ∑ i ∈ Finset.range n, P (E i) := by
    exact measure_biUnion_finset_le (Finset.range n) E
  have hSum : (∑ i ∈ Finset.range n, P (E i)) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2) := by
    calc
      (∑ i ∈ Finset.range n, P (E i)) ≤
          ∑ i ∈ Finset.range n, ENNReal.ofReal (r ^ 2 / 2) := by
        exact Finset.sum_le_sum (fun i hi => hCellENN i)
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2) := by
        simp [nsmul_eq_mul]
  have hFinR : (n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (by simp)
  calc
    (P (⋃ i ∈ Finset.range n, E i)).toReal ≤
        ((n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2)).toReal :=
      ENNReal.toReal_mono hFinR (hUnion.trans hSum)
    _ = (n : ℝ) * (r ^ 2 / 2) := by
      have hq : 0 ≤ r ^ 2 / 2 := by positivity
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq]


private theorem a07_coupling
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    ∀ n : ℕ, 0 < n →
      (P {ω : Ω | K ω ≠ Z n ω}).toReal ≤
        (n : ℝ) * (((δ n : ℝ)*L) ^ 2 / 2) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  dsimp only
  intro n hn
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun m => T / (m : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun m ω =>
    ((Finset.range m).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ m)
        (((i + 1 : ℕ) : ℝ≥0) * δ m) ×ˢ B) ≠ 0)).card
  have hRight (i : ℕ) :
      (((i + 1 : ℕ) : ℝ≥0) * δ n) =
        (i : ℝ≥0) * δ n + δ n := by
    simp [Nat.cast_add, add_mul]
  have hPath :=
    a07_mismatch
      X T B hB hNeg hν K hK hCount
  dsimp only at hPath
  have hAE : ∀ᵐ ω ∂P,
      ω ∈ {ω : Ω | K ω ≠ Z n ω} →
      ω ∈ (⋃ i ∈ Finset.range n,
        {ω : Ω | (2 : ℝ) ≤
          (NX ω (Ioc ((i : ℝ≥0) * δ n)
            (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal}) := by
    filter_upwards [hPath] with ω hω
    intro hBad
    rcases hω n hn hBad with ⟨i, hi, htwo⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, htwo⟩⟩
  have hBound :=
    a07_union_collision
      X (δ n) n B hB hNeg hν L hCollision
  dsimp only at hBound
  have hBound' :
      (P (⋃ i ∈ Finset.range n,
        {ω : Ω | (2 : ℝ) ≤
          (NX ω (Ioc ((i : ℝ≥0) * δ n)
            (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal})).toReal ≤
        (n : ℝ) * (((δ n : ℝ)*L) ^ 2 / 2) := by
    simpa only [NX, δ, hRight] using hBound
  change (P {ω : Ω | K ω ≠ Z n ω}).toReal ≤
      (n : ℝ) * (((δ n : ℝ)*L) ^ 2 / 2)
  have hmon := measure_mono_ae hAE
  have hfinite : P (⋃ i ∈ Finset.range n,
      {ω : Ω | (2 : ℝ) ≤
        (NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal}) ≠ ⊤ :=
    measure_ne_top P _
  exact (ENNReal.toReal_mono hfinite hmon).trans hBound'

private theorem a07_grid_coupling
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    Tendsto (fun n : ℕ => (P {ω : Ω | K ω ≠ Z n ω}).toReal)
      atTop (𝓝 (0 : ℝ)) := by
  classical
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun n ω =>
    ((Finset.range n).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
  let a : ℝ := (T : ℝ) * L
  have hCell (n : ℕ) :
      ((δ n : ℝ)*L) = a / (n : ℝ) := by
    dsimp only [δ, a]
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    ring
  have hUpper : Tendsto (fun n : ℕ =>
      (n : ℝ) * ((((δ n : ℝ)*L)) ^ 2 / 2))
      atTop (𝓝 (0 : ℝ)) := by
    convert (avram_a26_quadratic_uniform_cell_collision_budget_vanishes_20261116 a) using 1
    funext n
    rw [hCell n]
  have hSource :=
    a07_coupling
      X T B hB hNeg hν L hCollision K hK hCount
  have hBound : ∀ᶠ n : ℕ in atTop,
      (P {ω : Ω | K ω ≠ Z n ω}).toReal ≤
        (n : ℝ) * ((((δ n : ℝ)*L)) ^ 2 / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simpa only [NX, δ, Z] using hSource n hn
  have hNonneg : ∀ n : ℕ,
      0 ≤ (P {ω : Ω | K ω ≠ Z n ω}).toReal := by
    intro n
    exact ENNReal.toReal_nonneg
  change Tendsto (fun n : ℕ =>
    (P {ω : Ω | K ω ≠ Z n ω}).toReal) atTop (𝓝 (0 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hUpper (Filter.Eventually.of_forall hNonneg) hBound

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    ∃ (K : Ω → ℕ) (r : ℝ≥0), Measurable K ∧ HasLaw K (poissonMeasure r) P ∧
      (∀ᵐ ω ∂P, N ω = (K ω : ℝ≥0∞)) ∧
      (r : ℝ≥0∞) = (T : ℝ≥0∞) * X.ν B := by
  intro N
  let : IsProbabilityMeasure P := X.isProbability
  let C : Set ℝ := Iic (-(1 / ((j : ℝ) + 1)))
  let L : ℝ := (X.ν C).toReal
  let a : ℝ := (T : ℝ) * (X.ν B).toReal
  let b : ℝ := (T : ℝ) * L
  have hNeg : B ⊆ Iio (0 : ℝ) := fun y hy =>
    lt_of_le_of_lt (show y ≤ -(1 / ((j : ℝ) + 1)) from hSep hy)
      (neg_lt_zero.mpr (by positivity))
  have hν : X.ν B < ⊤ := (measure_mono hSep).trans_lt
    (avram_p2_e_compensator_original_negative_band_rate_finite_n X j)
  obtain ⟨K,hK,hCast,_,_⟩ := a07_band_moments X T B hB j hSep hν
  have hCount : ∀ᵐ ω ∂P, (K ω : ℝ) = (N ω).toReal := by
    filter_upwards [hCast] with ω hω
    change N ω = (K ω : ℝ≥0∞) at hω
    rw [hω,ENNReal.toReal_natCast]
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun n ω =>
    ((Finset.range n).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
  have hCollision (t : ℝ≥0) :
      (P {ω | (2 : ℝ) ≤ (NX ω (Ioc 0 t ×ˢ B)).toReal}).toReal ≤
        ((t : ℝ)*L)^2/2 := by
    obtain ⟨J,hJ,hJCast,hBound,hColl⟩ := a07_band_moments X t B hB j hSep hν
    simpa only [NX,L,C,ENNReal.toReal_mul,ENNReal.coe_toReal] using hColl
  obtain ⟨p,hp,hLaw⟩ := avram_a07_lsc_occupied_grid_binomial_all_activity
    X T B hB hNeg
  have hp' (n : ℕ) : (p n : ℝ) =
      1 - (P {ω | NX ω (Ioc 0 (δ n) ×ˢ B) = 0}).toReal := hp n
  have hLaw' : ∀ n, P.map (Z n) = Bin(n,p n) := hLaw
  have hBad : Tendsto (fun n => (P {ω | K ω ≠ Z n ω}).toReal) atTop (𝓝 0) :=
    a07_grid_coupling X T B hB hNeg hν L hCollision K hK hCount
  have hZ : ∀ n, Measurable (Z n) :=
    avram_a26_original_physical_occupied_grid_count_measurable_20261116 X T B hB
  have hInv : Tendsto (fun n : ℕ => (1 : ℝ)/n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hMul : Tendsto (fun n : ℕ => b^2 * ((1 : ℝ)/n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hInv)
  have hLower : Tendsto (fun n : ℕ => a-b^2*((1 : ℝ)/n)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds.sub hMul)
  have hBounds : ∀ᶠ n : ℕ in atTop,
      a-b^2*(1/(n:ℝ)) ≤ (n:ℝ)*(p n:ℝ) ∧
        (n:ℝ)*(p n:ℝ) ≤ a := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hn'
    obtain ⟨J,hJ,hJCast,hOcc,_⟩ := a07_band_moments X (δ n) B hB j hSep hν
    have hCell : (((δ n : ℝ≥0) : ℝ≥0∞)*X.ν B).toReal = a/(n:ℝ) := by
      simp only [δ,a,ENNReal.toReal_mul,ENNReal.coe_toReal,NNReal.coe_div,NNReal.coe_natCast]
      ring
    have hFull : (((δ n : ℝ≥0) : ℝ≥0∞)*X.ν C).toReal = b/(n:ℝ) := by
      simp only [δ,b,L,ENNReal.toReal_mul,ENNReal.coe_toReal,NNReal.coe_div,NNReal.coe_natCast]
      ring
    have hh : a/(n:ℝ)-(b/(n:ℝ))^2 ≤ (p n:ℝ) ∧ (p n:ℝ) ≤ a/(n:ℝ) := by
      rw [hp' n]
      simpa only [NX,C,hCell,hFull] using hOcc
    have hlow := mul_le_mul_of_nonneg_left hh.1 hn'.le
    have hupp := mul_le_mul_of_nonneg_left hh.2 hn'.le
    have heq : (n:ℝ)*(a/(n:ℝ)-(b/(n:ℝ))^2) = a-b^2*(1/(n:ℝ)) := by
      field_simp
      <;> ring
    have heq' : (n:ℝ)*(a/(n:ℝ)) = a := by field_simp
    rw [heq] at hlow
    rw [heq'] at hupp
    exact ⟨hlow,hupp⟩
  have hRate : Tendsto (fun n : ℕ => (n:ℝ)*(p n:ℝ)) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds
      (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)
  let r : ℝ≥0 := ((T:ℝ≥0∞)*X.ν B).toNNReal
  have hr : (r:ℝ) = a := by
    change (((T:ℝ≥0∞)*X.ν B).toNNReal : ℝ) = a
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hRate' : Tendsto (fun n : ℕ => (n:ℝ)*(p n:ℝ)) atTop (𝓝 (r:ℝ)) := by
    rw [hr]
    exact hRate
  have hApprox (k : ℕ) : Tendsto (fun n => Bin(n,p n) {k}) atTop (𝓝 (P.map K {k})) := by
    have hReal := avram_a26_source_count_coupling_implies_singleton_law_limit_20261116
      P K hK Z hZ p hLaw' hBad k
    exact avram_a26_finite_ENNReal_tendsto_from_real_cast_20261116
      (fun n => Bin(n,p n) {k}) (P.map K {k})
      (fun n => measure_ne_top _ _) (measure_ne_top _ _) hReal
  have hMap : P.map K = poissonMeasure r :=
    Measure.ext_of_singleton
      (avram_a25_binomial_cell_limit_identifies_poisson_singletons_20261115
        (P.map K) r p hRate' hApprox)
  have hFin : (T:ℝ≥0∞)*X.ν B ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ne_of_lt hν)
  refine ⟨K,r,hK,⟨hK.aemeasurable,hMap⟩,hCast,?_⟩
  exact ENNReal.coe_toNNReal hFin
