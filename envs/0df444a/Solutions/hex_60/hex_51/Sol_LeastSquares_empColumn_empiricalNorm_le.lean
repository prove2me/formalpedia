-- Prove2me | solution 1 for LeastSquares.empColumn_empiricalNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:59.707214+00:00
-- url     : https://prove2.me/submissions/551381c7-a80c-44bd-ada9-7597224aeb0b

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_8f.hex_1d.Thm_P2M_LeastSquares_empColumn_empiricalNorm_sq__bc99b1148962
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hcol : columnNormBound x) (j : Fin d) (hn : 0 < n) :
    empiricalNorm n (empColumn x j) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hcol_j := hcol j
  have h_sq : (empiricalNorm n (empColumn x j))^2 ≤ 1 := by
    rw [empColumn_empiricalNorm_sq']
    calc (n : ℝ)⁻¹ * ‖designMatrixColumn x j‖^2
        ≤ (n : ℝ)⁻¹ * (Real.sqrt n)^2 := by
          apply mul_le_mul_of_nonneg_left
          · exact sq_le_sq' (by linarith [norm_nonneg (designMatrixColumn x j)]) hcol_j
          · exact inv_nonneg.mpr (le_of_lt hn_pos)
      _ = (n : ℝ)⁻¹ * n := by rw [Real.sq_sqrt (le_of_lt hn_pos)]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hn_pos)
  have h_nonneg := empiricalNorm_nonneg n (empColumn x j)
  nlinarith [sq_nonneg (empiricalNorm n (empColumn x j))]
end LeastSquares
