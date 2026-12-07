-- Prove2me | solution 2 for Formalism.CL.CSharpG.norm_p_pow_r
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:41.293314+00:00
-- url     : https://prove2.me/submissions/2568c824-f910-48e8-89af-fae1af0deab6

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
theorem solution (n : ℕ) : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℝ)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
