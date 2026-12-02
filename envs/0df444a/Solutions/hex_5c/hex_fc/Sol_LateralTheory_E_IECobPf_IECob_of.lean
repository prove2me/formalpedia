-- Prove2me | solution 1 for LateralTheory.E.IECobPf.IECob_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:50:45.838719+00:00
-- url     : https://prove2.me/submissions/980d5a10-0438-4339-bebd-220119ad2fa9

import Definitions.hex_b6.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks
import Definitions.hex_42.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_IECobPf
import Theorems.hex_27.hex_5d.Thm_LateralTheory_E_IECobPf_et_cobase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.IECobPf
namespace LateralTheory.E.IECobPf
theorem _root_.solution : LateralTheory.E.ULAStalkPf.IECob := by
  intro A B C D f g u v sq hf
  have := et_cobase
  have hI : IE.IsStableUnderCobaseChange := by
    unfold IE; infer_instance
  exact hI.of_isPushout sq.flip hf
end LateralTheory.E.IECobPf
