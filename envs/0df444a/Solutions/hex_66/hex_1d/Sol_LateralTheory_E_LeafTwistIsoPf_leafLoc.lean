-- Prove2me | solution 1 for LateralTheory.E.LeafTwistIsoPf.leafLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:10:29.137402+00:00
-- url     : https://prove2.me/submissions/30145922-ec74-470d-bd13-ba7bea247221

import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
import Definitions.hex_76.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwInjPf
import Definitions.hex_f7.hex_71.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSurjPf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
import Definitions.hex_09.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfC
import Definitions.hex_06.hex_ba.Def_Development_EtaleCohomology_EtaleSheaves_ClassSecPf
import Definitions.hex_1b.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistIsoPf
import Theorems.hex_ec.hex_37.Thm_LateralTheory_E_ClassSecPf_ClassSec_of
import Theorems.hex_6f.hex_a8.Thm_LateralTheory_E_LocSecPfB_LocSec_of
import Theorems.hex_8b.hex_18.Thm_LateralTheory_E_LocSecPfC_LocSec_of
import Theorems.hex_45.hex_90.Thm_LateralTheory_E_LocSecPf_LocSec_of
import Theorems.hex_41.hex_37.Thm_LateralTheory_E_PullMonoPf_PullMono_of
import Theorems.hex_59.hex_e1.Thm_P2M_LateralTheory_E_LeafLocPf_LeafLoc_of__2c6be54cc106
import Theorems.hex_eb.hex_55.Thm_P2M_LateralTheory_E_LocSlicePf_LocSlice_of__896d3569ed8c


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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwistIsoPf
namespace LateralTheory.E.LeafTwistIsoPf
theorem _root_.solution : LateralTheory.E.LeafTwistPf.LeafLoc :=
  LateralTheory.E.LeafLocPf.LeafLoc_of' (LateralTheory.E.LocSecPfC.LocSec_of LateralTheory.E.ClassSecPf.ClassSec_of)
    (LateralTheory.E.LocSlicePf.LocSlice_of' LateralTheory.E.PullMonoPf.PullMono_of)
end LateralTheory.E.LeafTwistIsoPf
