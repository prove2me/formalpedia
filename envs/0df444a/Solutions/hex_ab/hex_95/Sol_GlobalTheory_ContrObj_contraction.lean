-- Prove2me | solution 1 for GlobalTheory.ContrObj.contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:13:58.944486+00:00
-- url     : https://prove2.me/submissions/0c4209c0-58ac-4c25-bc84-a03ab173fe8a

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_81.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniqueIsContr
import Theorems.hex_6a.hex_cc.Thm_GlobalTheory_ContrObj_contrHilbert
import Theorems.hex_20.hex_88.Thm_GlobalTheory_ContrObj_contrTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.ContrObj
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
namespace GlobalTheory.ContrObj
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels.Contraction := ⟨contrHilbert, contrTensor⟩
end GlobalTheory.ContrObj
