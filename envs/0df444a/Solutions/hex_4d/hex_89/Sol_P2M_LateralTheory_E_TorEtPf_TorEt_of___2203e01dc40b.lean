-- Prove2me | solution 1 for P2M_LateralTheory_E_TorEtPf_TorEt_of___2203e01dc40b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:14:21.195137+00:00
-- url     : https://prove2.me/submissions/d6825897-101a-4845-846a-b444ca4c54a3

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Theorems.hex_aa.hex_c6.Thm_P2M_LateralTheory_E_TorEtPf_TorEt_of__3ca5b7df788b
import Theorems.hex_ab.hex_bb.Thm_LateralTheory_E_TorEtPf_localEF_of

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
theorem _root_.solution (hF : LocF) (hG : LocG) : TorEt := TorEt_of' localEF_of hF hG
end LateralTheory.E.TorEtPf
