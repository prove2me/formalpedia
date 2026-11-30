-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafPBMap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:09:16.032406+00:00
-- url     : https://prove2.me/submissions/e2f94b1b-a209-4aeb-a817-f8b9a32bf28c

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_47.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBMapPf
import Theorems.hex_9f.hex_2b.Thm_LateralTheory_CohomologicalPurity_Thom_fMap_line
import Theorems.hex_5b.hex_37.Thm_LateralTheory_CohomologicalPurity_Thom_eMap_bij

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution : LeafPBMap := fun N R _ =>
  ⟨cstV N (sp R), prod.lift (fMap N (sp R)) (pullback.fst _ _), prod.lift_snd _ _,
    by rw [prod.lift_fst_assoc]; exact fMap_line N (sp R), fun n A _ => eMap_bij N R n A⟩
end LateralTheory.CohomologicalPurity.Thom
