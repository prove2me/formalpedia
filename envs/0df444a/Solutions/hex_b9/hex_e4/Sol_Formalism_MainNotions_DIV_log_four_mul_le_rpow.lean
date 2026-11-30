-- Prove2me | solution 1 for Formalism.MainNotions.DIV.log_four_mul_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:01.078941+00:00
-- url     : https://prove2.me/submissions/946898e5-27dd-4ae4-a16b-c57034fc1106

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (e x : ℝ) (he : 0 < e) (hx1 : 1 < x) (hx : (2 / e + 2) ^ (2 / e) ≤ x) :
    Real.log (4 * x) ≤ x ^ e := by
  have hx0 : 0 < x := by linarith
  have hc : 0 < 2 / e := by positivity
  have hy : 2 / e + 2 ≤ x ^ (e / 2) := by
    have h1 : ((2 / e + 2) ^ (2 / e)) ^ (e / 2) ≤ x ^ (e / 2) :=
      Real.rpow_le_rpow (by positivity) hx (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    have h2 : 2 / e * (e / 2) = 1 := by field_simp
    rwa [h2, Real.rpow_one] at h1
  have hlog : Real.log x ≤ 2 / e * x ^ (e / 2) := by
    have h := Real.log_le_rpow_div hx0.le (show 0 < e / 2 by positivity)
    have h2 : x ^ (e / 2) / (e / 2) = 2 / e * x ^ (e / 2) := by field_simp
    rwa [h2] at h
  have hsq : x ^ e = x ^ (e / 2) * x ^ (e / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  rw [Real.log_mul (by norm_num) hx0.ne', hsq]
  have hy0 : 0 ≤ x ^ (e / 2) := by linarith
  have h5 : (2 / e + 2) * x ^ (e / 2) ≤ x ^ (e / 2) * x ^ (e / 2) := mul_le_mul_of_nonneg_right hy hy0
  nlinarith
end Formalism.MainNotions.DIV
