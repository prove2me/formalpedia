-- Prove2me | solution 1 for GlobalTheory.T.log_norm_sq_gradient_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:31:40.393214+00:00
-- url     : https://prove2.me/submissions/26e3bbef-0d47-45c2-8ba9-827cb706785e

import Mathlib
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentity
import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentityStatement
import Theorems.hex_a1.hex_6f.Thm_GlobalTheory_logNormSq_coord_fderiv_sq_add_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (k : Fin e) (z : Fin e → ℂ), z k ≠ 0 → DifferentiableAt ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z ∧ ∀ w : Fin e → ℂ, (fderiv ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z w) ^ 2 + (fderiv ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z (Complex.I • w)) ^ 2 = 4 * ‖w k‖ ^ 2 / ‖z k‖ ^ 2 := by
  first | exact @GlobalTheory.logNormSq_coord_fderiv_sq_add_sq | exact GlobalTheory.logNormSq_coord_fderiv_sq_add_sq | (intros; apply GlobalTheory.logNormSq_coord_fderiv_sq_add_sq <;> assumption)
end _root_.GlobalTheory.T
