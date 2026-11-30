-- Prove2me | solution 1 for GlobalTheory.T.hasSum_fourier_series_of_exp_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:06.814442+00:00
-- url     : https://prove2.me/submissions/3979b917-c69c-4c2c-9005-18c76abf948f

import Mathlib
import Definitions.hex_ed.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecay
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecayStatement
import Theorems.hex_d0.hex_c7.Thm_GlobalTheory_TauPeriod_hasSum_cf_mul_ex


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
theorem _root_.solution : ∀ {g : ℕ} (f : (Fin g → ℂ) → ℂ), Differentiable ℂ f → (∀ (j : Fin g) z, f (z + Pi.single j 1) = f z) → (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n : Fin g → ℤ, ‖cf f n‖ ≤ M * Real.exp (-(2 * π * R) * l1 n)) → ∀ z : Fin g → ℂ, HasSum (fun n : Fin g → ℤ => cf f n * ex n z) (f z) := by
  first | exact @GlobalTheory.TauPeriod.hasSum_cf_mul_ex | exact GlobalTheory.TauPeriod.hasSum_cf_mul_ex | (intros; apply GlobalTheory.TauPeriod.hasSum_cf_mul_ex <;> assumption)
end _root_.GlobalTheory.T
