-- Prove2me | solution 1 for GlobalTheory.ProdNormSum.integral_inv_one_add_norm_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:09.0921+00:00
-- url     : https://prove2.me/submissions/615b4d94-c68a-4337-9130-f66ffc723aca

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_ProdNormSum_finrank_complexSpace
import Theorems.hex_ef.hex_b0.Thm_GlobalTheory_ProdNormSum_integral_Ioi_inv_one_add_pow_five

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum
namespace GlobalTheory.ProdNormSum
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun x : EuclideanSpace ℂ (Fin n) => ((1 + ‖x‖) ^ (2 * n + 4))⁻¹) ∧
      ∫ x : EuclideanSpace ℂ (Fin n), ((1 + ‖x‖) ^ (2 * n + 4))⁻¹ ≤
        ((n : ℝ) / 2 * 4 ^ n) * (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (1 / 2)) := by
  have hfr := finrank_complexSpace n
  haveI : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
  refine ⟨?_, ?_⟩
  · have h := integrable_one_add_norm (E := EuclideanSpace ℂ (Fin n))
      (μ := volume) (r := ((2 * n + 4 : ℕ) : ℝ)) (by rw [hfr]; push_cast; linarith)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  · have hp := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (fun y : ℝ => ((1 + y) ^ (2 * n + 4))⁻¹)
    rw [hfr] at hp
    simp only [nsmul_eq_mul, smul_eq_mul] at hp
    rw [hp]
    obtain ⟨hI, hI4⟩ := integral_Ioi_inv_one_add_pow_five
    have hle : ∫ y in Ioi (0 : ℝ), y ^ (2 * n - 1) * ((1 + y) ^ (2 * n + 4))⁻¹ ≤ 1 / 4 := by
      rw [← hI4]
      refine integral_mono_of_nonneg ?_ hI ?_
      · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
        have : (0 : ℝ) < y := hy
        simp only [Pi.zero_apply]
        positivity
      · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
        have hy0 : (0 : ℝ) < y := hy
        have hpow : (1 + y) ^ (2 * n + 4) = (1 + y) ^ (2 * n - 1) * (1 + y) ^ 5 := by
          rw [← pow_add]; congr 1; omega
        show y ^ (2 * n - 1) * ((1 + y) ^ (2 * n + 4))⁻¹ ≤ ((1 + y) ^ 5)⁻¹
        rw [hpow, mul_inv, ← mul_assoc]
        have h1 : y ^ (2 * n - 1) * ((1 + y) ^ (2 * n - 1))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, ← div_pow]
          exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 (by linarith))
        exact mul_le_of_le_one_left (by positivity) h1
    have hball : (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 1) =
        4 ^ n * (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (1 / 2)) := by
      simp only [Measure.real]
      rw [Measure.addHaar_ball_of_pos _ _ (by norm_num : (0 : ℝ) < 1 / 2), hfr,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc, pow_mul, ← mul_pow]
      norm_num
    rw [hball]
    have hc : 0 ≤ (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (1 / 2)) :=
      measureReal_nonneg
    have h4 : (0 : ℝ) ≤ 4 ^ n := by positivity
    have h2n : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by positivity
    have key := mul_le_mul_of_nonneg_left hle (show 0 ≤ ((2 * n : ℕ) : ℝ) *
      (4 ^ n * (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (1 / 2))) by positivity)
    calc _ = ((2 * n : ℕ) : ℝ) * (4 ^ n * (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (1 / 2))) *
          ∫ y in Ioi (0 : ℝ), y ^ (2 * n - 1) * ((1 + y) ^ (2 * n + 4))⁻¹ := by ring
      _ ≤ _ := key
      _ = _ := by push_cast; ring
end GlobalTheory.ProdNormSum
