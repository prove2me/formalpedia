-- Prove2me | solution 1 for LateralTheory.E.LeafClosedSH0PfCut.LeafClosedSH0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:11:31.949582+00:00
-- url     : https://prove2.me/submissions/6a7dbff8-dee6-4c14-a4c9-6e4558a34e09

import Definitions.hex_5d.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_EmptySec
import Definitions.hex_92.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_DerivUnit
import Definitions.hex_9d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_HensQuot
import Definitions.hex_30.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedSH0Of
import Theorems.hex_a7.hex_0a.Thm_LateralTheory_E_LeafClosedSH0PfEmpty_emptySec
import Theorems.hex_44.hex_a1.Thm_LateralTheory_E_LeafClosedSH0PfPrim_primLift
import Theorems.hex_8b.hex_9e.Thm_LateralTheory_E_LeafClosedSH0PfQuot_shQuot
import Theorems.hex_7f.hex_ca.Thm_LateralTheory_E_LeafClosedSH0Pf_LeafClosedSH0_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSH0PfCut
open LateralTheory.E.LeafClosedSH0Pf
namespace LateralTheory.E.LeafClosedSH0PfCut
theorem _root_.solution (hS : LeafSHSieve) : LateralTheory.E.LeafVanBPf.LeafClosedSH0 :=
  LateralTheory.E.LeafClosedSH0Pf.LeafClosedSH0_of hS LateralTheory.E.LeafClosedSH0PfQuot.shQuot
    LateralTheory.E.LeafClosedSH0PfEmpty.emptySec LateralTheory.E.LeafClosedSH0PfPrim.primLift
end LateralTheory.E.LeafClosedSH0PfCut
