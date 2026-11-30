-- Prove2me | solution 1 for Formalism.CL.content_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:53:02.246578+00:00
-- url     : https://prove2.me/submissions/4ff43bf3-17ff-4a8a-8236-07c050f40218

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Theorems.hex_21.hex_ce.Thm_Formalism_CL_one_le_p_real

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
theorem _root_.solution (g : ℕ) : Content p g (1 : PowerSeries ℚ_[p]) := by
  intro j
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · rw [norm_one]; exact one_le_pow₀ one_le_p_real
  · rw [norm_zero]; positivity
end Formalism.CL
