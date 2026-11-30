-- Prove2me | solution 1 for GlobalTheory.T.differentiableOn_summable_fourier_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:56.354813+00:00
-- url     : https://prove2.me/submissions/cd3fb4b4-12a8-4e06-990b-21995c88285d

import Mathlib
import Definitions.hex_c8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnSummableFourierSeries
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_a3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnSummableFourierSeriesStatement
import Theorems.hex_79.hex_8c.Thm_GlobalTheory_TauPeriod_differentiableOn_tsum_coeff_mul_ex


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
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {V : Set E} (d : (Fin g → ℤ) → E → ℂ), IsOpen V → (∀ n, DifferentiableOn ℂ (d n) V) → (∀ K ⊆ V, IsCompact K → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n, ∀ b ∈ K, ‖d n b‖ ≤ M * Real.exp (-(2 * π * R) * l1 n)) → DifferentiableOn ℂ (fun P : Pt E g => ∑' n, d n P.1 * ex n P.2) (cov V g) ∧ ∀ P : Pt E g, P.1 ∈ V → Summable (fun n => d n P.1 * ex n P.2) := by
  first | exact @GlobalTheory.TauPeriod.differentiableOn_tsum_coeff_mul_ex | exact GlobalTheory.TauPeriod.differentiableOn_tsum_coeff_mul_ex | (intros; apply GlobalTheory.TauPeriod.differentiableOn_tsum_coeff_mul_ex <;> assumption)
end _root_.GlobalTheory.T
