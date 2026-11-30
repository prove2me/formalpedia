-- Prove2me | solution 1 for GlobalTheory.T.theta_quasi_periodic_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:04:17.579292+00:00
-- url     : https://prove2.me/submissions/d2375406-04a7-4581-965b-5df2b8211ac1

import Mathlib
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Theorems.hex_f7.hex_08.Thm_GlobalTheory_QuasiPeriodicExp_exp_linear_of_quasiPeriodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ (c : Fl g → E → ℂ) (ψ : Pt E g → ℂ), DifferentiableOn ℂ ψ (cov U g) → (∀ P ∈ cov U g, ψ P ≠ 0) → (∀ l ∈ stdLat g, ∀ P ∈ cov U g, ψ (transl τ l P) = c l P.1 * ψ P) → ∃ a : E → Fin g → ℂ, DifferentiableOn ℂ a U ∧ ∀ P ∈ cov U g, ψ P = ψ (P.1, 0) * Complex.exp (a P.1 ⬝ᵥ P.2) := by
  first | exact @GlobalTheory.QuasiPeriodicExp.exp_linear_of_quasiPeriodic | exact GlobalTheory.QuasiPeriodicExp.exp_linear_of_quasiPeriodic | (intros; apply GlobalTheory.QuasiPeriodicExp.exp_linear_of_quasiPeriodic <;> assumption)
end _root_.GlobalTheory.T
