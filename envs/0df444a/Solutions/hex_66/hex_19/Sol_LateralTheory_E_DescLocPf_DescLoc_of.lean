-- Prove2me | solution 1 for LateralTheory.E.DescLocPf.DescLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:08:52.892985+00:00
-- url     : https://prove2.me/submissions/7ad7c2a9-ec70-4ede-8ec3-42c6616a4167

import Definitions.hex_b1.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_StalkCut
import Definitions.hex_03.hex_2e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut
open LateralTheory LateralTheory.E LateralTheory.E.DescLocPf
namespace LateralTheory.E.DescLocPf
theorem _root_.solution (hC : CokLoc) (hK : KerLoc) : LateralTheory.E.StalkCut.DescLoc := by
  intro hH q _ i n A Y φ hq P hpush het hlow D d hD hpts Y' w φ' hpo
  exact ⟨hC hH q i n φ hq P hpush het hlow D d hD hpts Y' w φ' hpo,
    hK hH q i n φ hq P hpush het hlow (fun C c hC' hpC => hC hH q i n φ hq P hpush het hlow C c hC' hpC) D d hD hpts Y' w φ' hpo⟩
end LateralTheory.E.DescLocPf
