-- Prove2me | solution 1 for GlobalTheory.T.flat_chern_log_hessian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:18.009166+00:00
-- url     : https://prove2.me/submissions/2bf8db1a-5be5-457a-8f2a-426c2aebd349

import Mathlib
import Definitions.hex_87.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessian
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_ec.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessianStatement
import Theorems.hex_79.hex_69.Thm_GlobalTheory_FlatHessian_dholo_dbar_log_metric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ} (hτ : IsPeriodMap B τ)
    (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P) (hc : ChernIsFlat B τ h)
    {b : E} (hb : b ∈ B) (z : Fin g → ℂ) (a c : Fin g),
    d10 (fun z' => d01 (fun z'' => (Real.log (h (b, z'')) : ℂ)) z' (ev c)) z (ev a) =
      -(π : ℂ) * (imPart τ b)⁻¹ a c := by
  first | exact @GlobalTheory.FlatHessian.dholo_dbar_log_metric | exact GlobalTheory.FlatHessian.dholo_dbar_log_metric | (intros; apply GlobalTheory.FlatHessian.dholo_dbar_log_metric <;> assumption)
end _root_.GlobalTheory.T
