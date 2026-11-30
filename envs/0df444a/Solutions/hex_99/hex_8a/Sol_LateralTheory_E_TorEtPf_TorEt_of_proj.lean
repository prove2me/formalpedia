-- Prove2me | solution 1 for LateralTheory.E.TorEtPf.TorEt_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:15:55.176313+00:00
-- url     : https://prove2.me/submissions/57a64dfd-e4fe-47d7-ab4a-92a3aeb026bc

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Theorems.hex_4d.hex_89.Thm_P2M_LateralTheory_E_TorEtPf_TorEt_of___2203e01dc40b
import Theorems.hex_7c.hex_67.Thm_LateralTheory_E_TorEtPf_locF_of
import Theorems.hex_40.hex_a4.Thm_LateralTheory_E_TorEtPf_locG_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorEtPf
namespace LateralTheory.E.TorEtPf
theorem _root_.solution (hF : ProjF) (hG : ProjG) : TorEt := TorEt_of'' (locF_of hF) (locG_of hG)
end LateralTheory.E.TorEtPf
