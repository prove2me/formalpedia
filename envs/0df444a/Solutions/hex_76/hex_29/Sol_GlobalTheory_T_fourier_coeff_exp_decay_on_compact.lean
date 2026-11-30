-- Prove2me | solution 1 for GlobalTheory.T.fourier_coeff_exp_decay_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:17.58303+00:00
-- url     : https://prove2.me/submissions/f9057a44-288e-41cb-ba1c-fef7a28a1423

import Mathlib
import Definitions.hex_9b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffExpDecayOnCompact
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffExpDecayOnCompactStatement
import Theorems.hex_09.hex_72.Thm_GlobalTheory_TauPeriod_fibreCoeff_decay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} (a : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ a (cov U g) → (∀ j : Fin g, ∀ P ∈ cov U g, a (P.1, P.2 + Pi.single j 1) = a P) → ∀ K ⊆ U, IsCompact K → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n : Fin g → ℤ, ∀ b ∈ K, ‖cf (fun z => a (b, z)) n‖ ≤ M * Real.exp (-(2 * π * R) * l1 n) := by
  first | exact @GlobalTheory.TauPeriod.fibreCoeff_decay | exact GlobalTheory.TauPeriod.fibreCoeff_decay | (intros; apply GlobalTheory.TauPeriod.fibreCoeff_decay <;> assumption)
end _root_.GlobalTheory.T
