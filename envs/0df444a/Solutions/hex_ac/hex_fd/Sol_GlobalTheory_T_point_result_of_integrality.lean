-- Prove2me | solution 1 for GlobalTheory.T.point_result_of_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:38:57.038499+00:00
-- url     : https://prove2.me/submissions/6b625932-d095-4fb3-b5e7-bb38d429618c

import Mathlib
import Definitions.hex_67.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineDegree
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_b7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineDegreeStatement
import Theorems.hex_23.hex_97.Thm_GlobalTheory_HalfGeo_pointSt_of_intSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HalfGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : IntSt → PointSt := by
  first | exact @GlobalTheory.HalfGeo.pointSt_of_intSt | exact GlobalTheory.HalfGeo.pointSt_of_intSt | (intros; apply GlobalTheory.HalfGeo.pointSt_of_intSt <;> assumption)
end _root_.GlobalTheory.T
