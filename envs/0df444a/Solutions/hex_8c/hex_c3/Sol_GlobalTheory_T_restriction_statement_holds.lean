-- Prove2me | solution 1 for GlobalTheory.T.restriction_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:17:19.164249+00:00
-- url     : https://prove2.me/submissions/14c22755-8467-4b2b-ba07-4d7fdbd4a81f

import Mathlib
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionStatementHolds
import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_7a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionStatementHoldsStatement
import Theorems.hex_cb.hex_6b.Thm_GlobalTheory_FlatModel_restrictSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : RestrictSt := by
  first | exact @GlobalTheory.FlatModel.restrictSt | exact GlobalTheory.FlatModel.restrictSt | (intros; apply GlobalTheory.FlatModel.restrictSt <;> assumption)
end _root_.GlobalTheory.T
