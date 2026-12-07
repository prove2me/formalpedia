-- Prove2me | solution 2 for Formalism.CL.CSharpG.norm_p_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:20:55.310228+00:00
-- url     : https://prove2.me/submissions/a48ce848-2db0-49f9-a498-fe063ed1b5eb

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
theorem solution : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := by 
  first | rfl | exact map_inv₀ _ _ | exact map_inv _ _ | exact map_div₀ _ _ _ | exact map_div _ _ _ | (ext; simp) | simp | simp_all | ring | omega
