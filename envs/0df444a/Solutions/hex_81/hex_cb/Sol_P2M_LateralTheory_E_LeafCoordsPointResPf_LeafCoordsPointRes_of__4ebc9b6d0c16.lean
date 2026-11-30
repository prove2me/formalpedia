-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of__4ebc9b6d0c16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:07:45.142133+00:00
-- url     : https://prove2.me/submissions/385edcb4-0215-4f53-b44c-a97e3c4784af

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Theorems.hex_2b.hex_85.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of
import Theorems.hex_53.hex_7a.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResT_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution (hD : LeafResDimI) (hY : LeafResY) : LeafCoordsPointRes :=
  LeafCoordsPointRes_of (LeafResT_of hD) hY
end LateralTheory.E.LeafCoordsPointResPf
