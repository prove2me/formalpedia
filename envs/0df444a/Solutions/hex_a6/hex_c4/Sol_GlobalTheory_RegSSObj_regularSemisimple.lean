-- Prove2me | solution 1 for GlobalTheory.RegSSObj.regularSemisimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:55.298073+00:00
-- url     : https://prove2.me/submissions/2e6ef432-1e17-4a1a-adb8-0db101d6b517

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_e0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleOf
import Definitions.hex_52.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleUnitaryGroupConcrete
import Theorems.hex_17.hex_75.Thm_GlobalTheory_RegSS_regularSemisimple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegSSObj
namespace GlobalTheory.RegSSObj
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple :=
  GlobalTheory.RegSS.regularSemisimple
end GlobalTheory.RegSSObj
