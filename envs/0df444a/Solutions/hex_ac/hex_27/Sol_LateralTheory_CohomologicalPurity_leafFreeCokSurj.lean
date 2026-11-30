-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.leafFreeCokSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:38:52.773875+00:00
-- url     : https://prove2.me/submissions/d23e1bc6-b30e-4a47-b879-549c822c914d

import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Theorems.hex_03.hex_27.Thm_P2M_LateralTheory_CohomologicalPurity___app_surj_9d39b722270d
import Theorems.hex_1c.hex_0e.Thm_LateralTheory_CohomologicalPurity_exists_finset_adjoin_laurent_preimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : LeafFreeCokSurj := by
  intro R _ A' B' A B i' i a b w h2
  constructor
  intro T s
  obtain ⟨v, rfl⟩ := π_app_surj R i (op T) s
  exact exists_finset_adjoin_laurent_preimage R i' i a b w h2 T v
end LateralTheory.CohomologicalPurity
