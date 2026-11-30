-- Prove2me | solution 1 for LateralTheory.E.LeafKunnethCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:39:16.703524+00:00
-- url     : https://prove2.me/submissions/32300b61-bfa4-4b30-b198-90d4f420a375

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
import Definitions.hex_bb.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunnethCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunnethCut
namespace LateralTheory.E.LeafKunnethCut
theorem _root_.solution (hL : LeafKunLocal) (hG : LeafKunGlobal) : LateralTheory.E.E8.EtaleKunneth := by
  intro hB q _ k _ _ hq X Y p r _ _ _ _ S _ deg j b hb
  exact hG hB q k hq r S deg j b hb (hL hB q k hq r S deg j b hb) p
end LateralTheory.E.LeafKunnethCut
