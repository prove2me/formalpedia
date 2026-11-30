-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafTwSecPf_LeafTwSec_of__1cae1a3fc603
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:46:40.718984+00:00
-- url     : https://prove2.me/submissions/1841a3bd-6fb9-4532-afc3-0deba1e3e673

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
import Theorems.hex_ef.hex_f9.Thm_LateralTheory_E_LeafTwSecPf_LeafTwSec_of
import Theorems.hex_2a.hex_c8.Thm_LateralTheory_E_LeafTwSecPf_LeafTwLB_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwSecPf
namespace LateralTheory.E.LeafTwSecPf
theorem _root_.solution (hI : LeafTwInj) (hS : LeafTwSurj) : LateralTheory.E.LeafTwistPf.LeafTwSec :=
  LeafTwSec_of (LeafTwLB_of hI hS)
end LateralTheory.E.LeafTwSecPf
