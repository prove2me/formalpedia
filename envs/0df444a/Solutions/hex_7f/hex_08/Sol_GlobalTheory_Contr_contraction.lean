-- Prove2me | solution 1 for GlobalTheory.Contr.contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:22:33.804713+00:00
-- url     : https://prove2.me/submissions/3b3af8c2-6cb8-447e-8e64-04c54a388abd

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
import Theorems.hex_eb.hex_08.Thm_GlobalTheory_Contr_contrHilbert
import Theorems.hex_c4.hex_a9.Thm_GlobalTheory_Contr_contrTensor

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
open GlobalTheory GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
namespace GlobalTheory.Contr
theorem _root_.solution : Contraction := ⟨contrHilbert, contrTensor⟩
end GlobalTheory.Contr
