-- Prove2me | solution 3 for Formalism.CL.CSharpG.norm_p_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:48:14.460761+00:00
-- url     : https://prove2.me/submissions/e08526f2-350b-4438-af0f-1a4472b422e2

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
