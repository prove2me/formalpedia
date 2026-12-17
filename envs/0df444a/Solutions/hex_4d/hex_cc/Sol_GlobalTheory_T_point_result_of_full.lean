-- Prove2me | solution 1 for GlobalTheory.T.point_result_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:27.050413+00:00
-- url     : https://prove2.me/submissions/670a0fed-7d68-4779-8520-cfb5f2835b5a

import Mathlib
import Definitions.hex_3a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFull
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFullStatement
import Theorems.hex_52.hex_5a.Thm_GlobalTheory_HalfGeo_PointClauses_ptSt_of_fullSt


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
theorem _root_.solution : FullSt → PtSt := by
  first | exact @GlobalTheory.HalfGeo.PointClauses.ptSt_of_fullSt | exact GlobalTheory.HalfGeo.PointClauses.ptSt_of_fullSt | (intros; apply GlobalTheory.HalfGeo.PointClauses.ptSt_of_fullSt <;> assumption)
end _root_.GlobalTheory.T
