-- Prove2me | solution 1 for P2M_LateralTheory_E_TorEtPf_TorEt_of__3ca5b7df788b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:12:08.814814+00:00
-- url     : https://prove2.me/submissions/5155f788-d589-4a13-a279-cfa38b270afa

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Theorems.hex_51.hex_af.Thm_LateralTheory_E_TorEtPf_TorEt_of
import Theorems.hex_92.hex_bd.Thm_LateralTheory_E_TorEtPf_localGlue_of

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
theorem _root_.solution (hE : LocalEF) (hF : LocF) (hG : LocG) : TorEt := TorEt_of (localGlue_of hE) hF hG
end LateralTheory.E.TorEtPf
