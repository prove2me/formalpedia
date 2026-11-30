-- Prove2me | solution 1 for LateralTheory.E.TorEtPf.localGlue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:24.876013+00:00
-- url     : https://prove2.me/submissions/9c9ee568-101a-4f6f-ad0c-34ba70ffbf8c

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Theorems.hex_b1.hex_0d.Thm_LateralTheory_E_TorEtPf_surj_glue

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
theorem _root_.solution (h : LocalEF) : LocalGlue := by
  intro S C ι _ _ _ _ _ f g hfg ⟨ef⟩ ⟨eg⟩
  obtain ⟨h1, h2⟩ := h S C ι f g hfg ⟨ef⟩ ⟨eg⟩
  exact ⟨h1, h2, surj_glue S C ι f g hfg ef eg⟩
end LateralTheory.E.TorEtPf
