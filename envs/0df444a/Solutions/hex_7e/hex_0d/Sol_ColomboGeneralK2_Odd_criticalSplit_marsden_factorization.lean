-- Prove2me | solution 1 for ColomboGeneralK2.Odd.criticalSplit_marsden_factorization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:54.989904+00:00
-- url     : https://prove2.me/submissions/fcd8bba5-c5d8-4d1b-b264-06c74a7a341e

import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
import Theorems.hex_56.hex_bb.Thm_ColomboGeneralK2_Odd_splitMatrix_left_col
import Theorems.hex_97.hex_0b.Thm_ColomboGeneralK2_Odd_splitMatrix_right_col

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ)
    (hinside : SamplesInsideAnchors D x) :
    splitMatrix (m - 2) x D.s D.u =
      bsplineCollocation D x * twoFanCoefficientMatrix D := by
  ext row col
  rcases hcol' : (twoFanColumnEquiv m).symm col with j | j
  · have hcol : col = twoFanColumnEquiv m (Sum.inl j) := by
      rw [← hcol']
      exact ((twoFanColumnEquiv m).apply_symm_apply col).symm
    rw [hcol]
    exact splitMatrix_left_col D hm x hinside row j
  · have hcol : col = twoFanColumnEquiv m (Sum.inr j) := by
      rw [← hcol']
      exact ((twoFanColumnEquiv m).apply_symm_apply col).symm
    rw [hcol]
    exact splitMatrix_right_col D hm x hinside row j
end ColomboGeneralK2.Odd
