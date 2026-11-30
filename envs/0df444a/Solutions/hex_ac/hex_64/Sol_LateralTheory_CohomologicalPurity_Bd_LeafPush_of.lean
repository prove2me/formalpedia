-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.LeafPush_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:11.001692+00:00
-- url     : https://prove2.me/submissions/95ddc089-6715-488b-8ccc-db6029152c43

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e0.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_PresSheafify
import Theorems.hex_68.hex_35.Thm_LateralTheory_CohomologicalPurity_Bd_PushPf_pres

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
open LateralTheory.CohomologicalPurity.Bd.PushPf
namespace LateralTheory.CohomologicalPurity.Bd
theorem _root_.solution : LateralTheory.CohomologicalPurity.Bd.LeafPush := by
  intro R _ U E E' D f g l r h p
  have := pres R p
  exact (chains R ⋙ HomologicalComplex.eval _ _ p).map_isPushout h
end LateralTheory.CohomologicalPurity.Bd
