-- Prove2me | solution 1 for GlobalTheory.T.non_field_type_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:12.527161+00:00
-- url     : https://prove2.me/submissions/072b7447-a85f-46e7-91a2-9ab35b6bdcc8

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishing
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_f3.hex_ee.Thm_GlobalTheory_NonFieldType_nonFieldTypeVanishing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.NonFieldTypeVanishing := by
  first | exact @GlobalTheory.NonFieldType.nonFieldTypeVanishing | exact GlobalTheory.NonFieldType.nonFieldTypeVanishing | (intros; apply GlobalTheory.NonFieldType.nonFieldTypeVanishing <;> assumption)
end _root_.GlobalTheory.T
