-- Prove2me | solution 1 for P2M_LateralTheory_E_DescLocPf_Fine_DescLoc_of__4b296ef4d797
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:49:35.563142+00:00
-- url     : https://prove2.me/submissions/a39af797-778a-49fa-882b-92e663b760f9

import Definitions.hex_03.hex_2e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Theorems.hex_fc.hex_33.Thm_LateralTheory_E_DescLocPf_Fine_CokLoc_of
import Theorems.hex_66.hex_19.Thm_LateralTheory_E_DescLocPf_DescLoc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory LateralTheory.E LateralTheory.E.DescLocPf LateralTheory.E.DescLocPf.Fine
namespace LateralTheory.E.DescLocPf.Fine
theorem _root_.solution (hKC : KillCok) (hTC : TruncCok) (hK : KerLoc) : LateralTheory.E.StalkCut.DescLoc :=
  DescLoc_of (CokLoc_of hKC hTC) hK
end LateralTheory.E.DescLocPf.Fine
