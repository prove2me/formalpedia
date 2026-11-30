-- Prove2me | solution 1 for GlobalTheory.T.theta_factor_norm_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:20:08.813207+00:00
-- url     : https://prove2.me/submissions/8c8e0c7e-5f19-4465-8b16-2dd545c78f13

import Mathlib
import Definitions.hex_53.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNormInvariance
import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_b8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNormInvarianceStatement
import Theorems.hex_68.hex_39.Thm_GlobalTheory_ThetaMetInv_theta_metric_invariance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ), GlobalTheory.IsSiegel τ → ∀ (l : Fl g) (z : Fin g → ℂ), Real.exp (-2 * π * ((fun i => ((z + per τ l) i).im) ⬝ᵥ (((τ.map Complex.im)⁻¹) *ᵥ fun i => ((z + per τ l) i).im))) * ‖Complex.exp (2 * π * Complex.I * thetaExp τ l z)‖ ^ 2 = Real.exp (-2 * π * ((fun i => (z i).im) ⬝ᵥ (((τ.map Complex.im)⁻¹) *ᵥ fun i => (z i).im))) := by
  first | exact @GlobalTheory.ThetaMetInv.theta_metric_invariance | exact GlobalTheory.ThetaMetInv.theta_metric_invariance | (intros; apply GlobalTheory.ThetaMetInv.theta_metric_invariance <;> assumption)
end _root_.GlobalTheory.T
