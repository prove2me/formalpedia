-- Prove2me | solution 1 for Formalism.L2.DIV.FunSharpTop.pow_absorb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T21:49:12.991625+00:00
-- url     : https://prove2.me/submissions/3e864185-042b-479c-be3b-e7e785530190

import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_ce.hex_23.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_MidExp
import Definitions.hex_1e.hex_a8.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_PointB
import Definitions.hex_ef.hex_e6.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_FunTop
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.Pk Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx Formalism.L2.Top3 Formalism.L2.Top4 Formalism.L2.RowDataTransport Formalism.L2.DIV.Arith4S
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.FunSharpTop
namespace Formalism.L2.DIV.FunSharpTop
theorem _root_.solution (x B l CH : ℝ) (hx : 56 ≤ x) (hB : 1 ≤ B) (hl : l ≤ 4 * B) :
    x ^ CH * B + 14 * l ≤ x ^ (max CH 1 + 1) * B := by
  have hx1 : 1 ≤ x := by linarith
  have hM : x ^ CH ≤ x ^ (max CH 1) := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have hM1 : x ≤ x ^ (max CH 1) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (max CH 1) := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  have hsplit : x ^ (max CH 1 + 1) = x ^ (max CH 1) * x := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [hsplit]
  have hB0 : 0 ≤ B := by linarith
  have hPx : x ^ CH + 56 ≤ x ^ (max CH 1) * x := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x ^ (max CH 1)) (by linarith : (0 : ℝ) ≤ x - 56)]
  have h2 := mul_le_mul_of_nonneg_right hPx hB0
  nlinarith
end Formalism.L2.DIV.FunSharpTop
