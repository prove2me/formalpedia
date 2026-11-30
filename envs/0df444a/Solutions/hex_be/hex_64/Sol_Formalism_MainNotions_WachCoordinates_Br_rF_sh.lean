-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.rF_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:16:44.66674+00:00
-- url     : https://prove2.me/submissions/91848b3f-4ba7-49d6-b620-b374ec41f809

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
import Theorems.hex_fd.hex_ca.Thm_Formalism_MainNotions_WachCoordinates_Br_Hmax_sh
import Theorems.hex_b6.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_sBd_sh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {n : ℕ} (a : ZMod n)
variable [NeZero n]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (l : ℕ) (H : ZMod n → ℕ) (i : ZMod n) : rF l n (sh a H) i = rF l n H (i - a) := by
  unfold rF
  rw [sBd_sh, Hmax_sh]
end Formalism.MainNotions.WachCoordinates.Br
