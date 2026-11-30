-- Prove2me | solution 1 for ColomboGeneralK2.Odd.bsplineCollocation_maximalMinor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:43.441682+00:00
-- url     : https://prove2.me/submissions/ff189f2a-aac1-489f-b4d9-4bdec0e9e731

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_36.hex_ab.Thm_ColomboGeneralK2_Odd_fineCollocation_tn
import Theorems.hex_d7.hex_e7.Thm_ColomboGeneralK2_Odd_fineRefineMatrix_tn
import Theorems.hex_1b.hex_d7.Thm_ColomboGeneralK2_Odd_fineFactor_eq
import Theorems.hex_de.hex_73.Thm_ColomboGeneralK2_Odd_matrixMinor_mul_nonneg


set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ) (hx : StrictMono x)
    (hinside : SamplesInsideAnchors D x)
    (cols : Fin (2 * m) ↪o Fin (3 * m - 1)) :
    0 ≤ matrixMinor (bsplineCollocation D x)
      (OrderEmbedding.id _) cols := by
  letI : NeZero (4 * m - 2 + 2 * m * (m - 1)) := ⟨by have hm := D.hm; omega⟩
  have hfac := fineFactor_eq D x
  have hB := fineCollocation_tn D x hx hinside
  have hC := fineRefineMatrix_tn D x
  rw [hfac]
  exact matrixMinor_mul_nonneg (fineCollocation D x) (fineRefineMatrix D x) hB hC
    (OrderEmbedding.id _) cols
end ColomboGeneralK2.Odd
