-- Prove2me | solution 1 for Formalism.CL.content_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:11:50.161243+00:00
-- url     : https://prove2.me/submissions/39d7407b-d554-4e8e-b1cd-657c7285257e

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Theorems.hex_e0.hex_b8.Thm_Formalism_CL_sum_norm_le
import Theorems.hex_ff.hex_cb.Thm_Formalism_CL_term_le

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
theorem _root_.solution (g : ℕ) (f f' : PowerSeries ℚ_[p]) (hf : Content p g f)
    (hf' : Content p g f') : Content p g (f * f') := by
  intro j
  rw [PowerSeries.coeff_mul]
  apply sum_norm_le _ _ (by positivity)
  intro x hx
  have := term_le (p ^ g) x.1 x.2 _ _ (hf x.1) (hf' x.2)
  rwa [mem_antidiagonal.mp hx] at this
end Formalism.CL
