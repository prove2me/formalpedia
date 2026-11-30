-- Prove2me | solution 1 for Formalism.CL.content_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:53:29.70892+00:00
-- url     : https://prove2.me/submissions/95db4b7f-328a-47c9-870f-048eb37cb118

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Theorems.hex_ae.hex_21.Thm_Formalism_CL_content_mul
import Theorems.hex_ab.hex_50.Thm_Formalism_CL_content_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution (g : ℕ) (f : PowerSeries ℚ_[p]) (hf : Content p g f) (y : ℕ) :
    Content p g (f ^ y) := by
  induction y with
  | zero => rw [pow_zero]; exact content_one g
  | succ y ih => rw [pow_succ]; exact content_mul g _ _ ih hf
end Formalism.CL
