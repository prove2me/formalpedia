-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:14.578921+00:00
-- url     : https://prove2.me/submissions/88f28e62-0fd6-4029-90dd-27f86614f75f

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.KMajSum
theorem _root_.solution {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((1 + x + y) ^ 5 * (1 + z) ^ 3)⁻¹ ≤
      ((1 + x) ^ (5 / 2 : ℝ))⁻¹ * (((1 + y) ^ (5 / 2 : ℝ))⁻¹ * ((1 + z) ^ (5 / 2 : ℝ))⁻¹) := by
  have hX : 0 < 1 + x := by linarith
  have hY : 0 < 1 + y := by linarith
  have hZ : 0 < 1 + z := by linarith
  have hS : 0 < 1 + x + y := by linarith
  have h1 : (1 + x) ^ (5 / 2 : ℝ) * (1 + y) ^ (5 / 2 : ℝ) ≤ (1 + x + y) ^ 5 := by
    rw [← Real.mul_rpow hX.le hY.le]
    have hle : (1 + x) * (1 + y) ≤ (1 + x + y) ^ 2 := by nlinarith [mul_nonneg hx hy]
    calc ((1 + x) * (1 + y)) ^ (5 / 2 : ℝ)
        ≤ ((1 + x + y) ^ 2) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (1 + x + y) ^ 5 := by
          rw [← Real.rpow_natCast (1 + x + y) 2, ← Real.rpow_mul hS.le,
            ← Real.rpow_natCast (1 + x + y) 5]
          norm_num
  have h2 : (1 + z) ^ (5 / 2 : ℝ) ≤ (1 + z) ^ 3 := by
    rw [← Real.rpow_natCast (1 + z) 3]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hA : 0 < (1 + x) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have hB : 0 < (1 + y) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hY _
  have hC : 0 < (1 + z) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hZ _
  have key : (1 + x) ^ (5 / 2 : ℝ) * ((1 + y) ^ (5 / 2 : ℝ) * (1 + z) ^ (5 / 2 : ℝ)) ≤
      (1 + x + y) ^ 5 * (1 + z) ^ 3 := by
    rw [← mul_assoc]
    exact mul_le_mul h1 h2 hC.le (by positivity)
  rw [← mul_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) key
end GlobalTheory.CompanionTheory.KMajSum
