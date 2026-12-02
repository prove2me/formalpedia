-- Prove2me | solution 1 for LateralTheory.E.TruncCokPf.TruncCok_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:15:09.609508+00:00
-- url     : https://prove2.me/submissions/51b6237f-7711-4662-b3b1-6c394a19e001

import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Definitions.hex_09.hex_0b.Def_Development_EtaleCohomology_EtaleSheaves_TruncCokPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf Opposite
open LateralTheory LateralTheory.E LateralTheory.E.TruncCokPf
namespace LateralTheory.E.TruncCokPf
theorem _root_.solution (hD : Desc) (hL : Levels) : LateralTheory.E.DescLocPf.Fine.TruncCok := by
  intro hH q _ i n A Y φ hq P hpush het hlow D d hD' Y' w φ' hpo E e Y'' u φ'' he hs hE hpo' m hm y hy
  exact hD hH (ZMod q) (tw q i) n e φ' u φ'' hpo' he hs
    (hL hH q i n φ hq P hpush het hlow D d hD' Y' w φ' hpo E e Y'' u φ'' hpo' he hs hE) m hm y hy
end LateralTheory.E.TruncCokPf
