-- Prove2me | solution 1 for Formalism.CL.CSharpG.norm_p_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:41:12.403796+00:00
-- url     : https://prove2.me/submissions/7a341db8-0cde-4004-b8d1-7fc27c7a3b85

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := by
  rw [norm_inv, Padic.norm_p, inv_inv]
end Formalism.CL.CSharpG
