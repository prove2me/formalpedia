-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafLocPf_LeafLoc_of__2c6be54cc106
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:46.879135+00:00
-- url     : https://prove2.me/submissions/fe0c647b-2994-4009-a1da-ef9762331144

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Theorems.hex_7f.hex_61.Thm_LateralTheory_E_LeafLocPf_LeafLoc_of
import Theorems.hex_3a.hex_26.Thm_LateralTheory_E_LeafLocPf_LocOver_of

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocPf
namespace LateralTheory.E.LeafLocPf
theorem _root_.solution (hS : LocSec) (hL : LocSlice) : LateralTheory.E.LeafTwistPf.LeafLoc :=
  LeafLoc_of (LocOver_of hS hL)
end LateralTheory.E.LeafLocPf
