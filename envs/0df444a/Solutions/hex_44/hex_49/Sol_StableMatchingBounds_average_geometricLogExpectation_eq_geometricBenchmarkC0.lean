-- Prove2me | solution 1 for StableMatchingBounds.average_geometricLogExpectation_eq_geometricBenchmarkC0
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:05:01.962438+00:00
-- url     : https://prove2.me/submissions/e24ce86c-04b2-4664-8591-507e8504ccbc

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Theorems.hex_8a.hex_64.Thm_StableMatchingBounds_geometricLogExpectation_eq_tsum
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 固定した成功確率で現れる級数の各項は非負である。 -/
private theorem geometricLog_term_nonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg x))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _))
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))

/-- 幾何分布ベンチマークの級数の各項は非負である。 -/
private theorem geometricBenchmark_term_nonneg (k : ℕ) :
    0 ≤ 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
  have hk : 1 ≤ (k + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hk)) (by positivity)

/-- 幾何分布ベンチマークの級数は収束する。 -/
private theorem summable_geometricBenchmark_terms :
    Summable (fun k : ℕ =>
      2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))) := by
  have hMajor : Summable (fun k : ℕ => 4 * ((k + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have hPower := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (4 : ℝ)
  apply hMajor.of_nonneg_of_le geometricBenchmark_term_nonneg
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hj' : 1 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hLog := Real.log_le_rpow_div (x := j) hj.le (show (0 : ℝ) < 1 / 2 by norm_num)
  calc
    2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) =
        2 * Real.log j / ((j + 1) * (j + 2)) := by
      dsimp [j]
      ring_nf
    _ ≤ 2 * Real.log j / (j * j) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg hj'))
        (mul_pos hj hj) (mul_le_mul (by linarith) (by linarith) hj.le (by linarith))
    _ ≤ 4 * j ^ (1 / 2 : ℝ) / (j * j) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hj.le hj.le)
      linarith
    _ = 4 * (j ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show j * j = j ^ (2 : ℝ) by rw [Real.rpow_two, pow_two], mul_div_assoc,
        ← Real.rpow_sub hj, show (1 / 2 : ℝ) - 2 = -(3 / 2) by norm_num, Real.rpow_neg hj.le]

/-- 成功確率を固定すると、期待値の級数は収束する。 -/
private theorem summable_geometricLog_terms {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let q := 1 - x
  have hq : 0 < q := sub_pos.mpr hx.2
  have hqNorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le]
    dsimp [q]
    linarith [hx.1]
  have hPolynomial := summable_pow_mul_geometric_of_norm_lt_one 2 hqNorm
  have hShift := (summable_nat_add_iff 1).mpr hPolynomial
  have hMajor : Summable (fun k : ℕ => (k + 1 : ℝ) ^ 2 * q ^ k) := by
    apply (hShift.mul_right q⁻¹).congr
    intro k
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ q k, mul_assoc, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]
  apply hMajor.of_nonneg_of_le (geometricLog_term_nonneg hx)
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hxSquared : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hx.1.le zero_le_one)]
  have hLog : Real.log j ≤ j :=
    (Real.log_le_sub_one_of_pos hj).trans (sub_le_self _ zero_le_one)
  change j * x ^ 2 * q ^ k * Real.log j ≤ j ^ 2 * q ^ k
  calc
    j * x ^ 2 * q ^ k * Real.log j ≤ j * x ^ 2 * q ^ k * j :=
      mul_le_mul_of_nonneg_left hLog
        (mul_nonneg (mul_nonneg hj.le (sq_nonneg x)) (pow_nonneg hq.le _))
    _ ≤ j * 1 * q ^ k * j := by gcongr
    _ = j ^ 2 * q ^ k := by ring

/-- 優先度についての平均は可積分で、原稿の収束級数に等しい。 -/
private theorem geometricLogExpectation_integrable_and_average :
    Integrable geometricLogExpectation ((volume : Measure ℝ).restrict (Set.Icc 0 1)) ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))[geometricLogExpectation] =
        geometricBenchmarkC0 := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let term (k : ℕ) (x : ℝ) := (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (k : ℕ) : Continuous (term k) := by
    unfold term
    fun_prop
  have hInt (k : ℕ) : Integrable (term k) μ := (hContinuous k).integrableOn_Icc
  have hOfReal :
      (fun x => ENNReal.ofReal (geometricLogExpectation x)) =ᵐ[μ]
        (fun x => ∑' k, ENNReal.ofReal (term k x)) := by
    filter_upwards [hInside] with x hx
    rw [geometricLogExpectation_eq_tsum hx]
    exact ENNReal.ofReal_tsum_of_nonneg (geometricLog_term_nonneg hx) (summable_geometricLog_terms hx)
  have hNonneg : 0 ≤ᵐ[μ] geometricLogExpectation := by
    filter_upwards [hInside] with x hx
    change 0 ≤ geometricLogExpectation x
    rw [geometricLogExpectation_eq_tsum hx]
    exact tsum_nonneg (geometricLog_term_nonneg hx)
  have hMeasTerm (k : ℕ) : Measurable (fun x => ENNReal.ofReal (term k x)) :=
    (hContinuous k).measurable.ennreal_ofReal
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (geometricLogExpectation x)) μ :=
    (Measurable.ennreal_tsum hMeasTerm).aemeasurable.congr hOfReal.symm
  have hMeas : AEStronglyMeasurable geometricLogExpectation μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (k : ℕ) :
      (∫ x, term k x ∂μ) =
        2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
    have hFactor : term k = fun x => ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (x ^ 2 * (1 - x) ^ k) := by
      funext x
      unfold term
      ring
    rw [hFactor, integral_const_mul]
    change ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) = _
    rw [integral_geometric_weight]
    have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (geometricLogExpectation x) ∂μ) =
        ENNReal.ofReal geometricBenchmarkC0 := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum (fun k => (hMeasTerm k).aemeasurable)]
    have hCast (k : ℕ) : (∫⁻ x, ENNReal.ofReal (term k x) ∂μ) =
        ENNReal.ofReal (∫ x, term k x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt k)
        (hInside.mono fun _ hx => geometricLog_term_nonneg hx k)).symm
    simp_rw [hCast, hTermIntegral]
    unfold geometricBenchmarkC0
    exact (ENNReal.ofReal_tsum_of_nonneg geometricBenchmark_term_nonneg
      summable_geometricBenchmark_terms).symm
  refine ⟨⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · change (∫ x, geometricLogExpectation x ∂μ) = geometricBenchmarkC0
    rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg geometricBenchmark_term_nonneg)

end StableMatchingBounds

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution :
    ((volume : Measure ℝ).restrict (Set.Icc 0 1))[geometricLogExpectation] =
      geometricBenchmarkC0 :=
  geometricLogExpectation_integrable_and_average.2
