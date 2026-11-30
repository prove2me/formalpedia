-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.LeafCoordsPointRes_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:15:55.501258+00:00
-- url     : https://prove2.me/submissions/ade8a98c-6a07-4cd5-90e2-49478727d526

import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
import Theorems.hex_da.hex_80.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResDimQ_of
import Theorems.hex_7b.hex_c1.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResY_of
import Theorems.hex_6e.hex_b0.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResSpanD_of
import Theorems.hex_1a.hex_be.Thm_P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of___a1aaed615dca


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
theorem _root_.solution (hQ : LeafResDimQe) (hK : LeafResKer) : LeafCoordsPointRes :=
  LeafCoordsPointRes_of'' (LeafResSpanD_of (LeafResDimQ_of hQ)) (LeafResY_of hK hQ)
end LateralTheory.E.LeafCoordsPointResPf
