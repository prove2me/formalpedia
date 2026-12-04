-- Prove2me | solution 1 for GlobalTheory.ContrObj.contrHilbert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:43.684566+00:00
-- url     : https://prove2.me/submissions/191cf647-4479-462c-9388-67ee5c2ca0da

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_81.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniqueIsContr
import Theorems.hex_af.hex_b5.Thm_GlobalTheory_ContrObj_existsUnique_isContr
import Theorems.hex_b3.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ContractionTensorModels_contrProps_of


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
theorem _root_.solution : ContrHilbert := by
  intro H₁ H₂ FF _ _ _ _ _ _ _ _ _ G₁ G₂ _ _ π₁ π₂ ρ Tm hI hE
  exact ⟨existsUnique_isContr hI, fun It hC => contrProps_of hI hE hC⟩
end GlobalTheory.ContrObj
