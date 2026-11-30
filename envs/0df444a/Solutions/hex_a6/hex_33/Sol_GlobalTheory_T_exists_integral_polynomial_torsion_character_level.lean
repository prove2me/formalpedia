-- Prove2me | solution 1 for GlobalTheory.T.exists_integral_polynomial_torsion_character_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:12:32.752968+00:00
-- url     : https://prove2.me/submissions/f986640a-236a-4dd3-be9d-9faa6b2f626a

import Mathlib
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolynomialTorsionCharacterLevel
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolynomialTorsionCharacterLevelStatement
import Theorems.hex_69.hex_4f.Thm_GlobalTheory_ConvSer_exists_intg_polynomial_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (p : ℕ) [Fact p.Prime] (F : FormalGroup K), Intg F.toPowerSeries → ∀ t : ℕ → K, (∀ n, ‖t n‖ < 1) → t 0 = 0 → t 1 ≠ 0 → (∀ n, ev1 (nMul F p) (t (n + 1)) = t n) → ∀ (n : ℕ) (ζ : K), ζ ^ (p ^ n) = 1 → ∃ g : Polynomial K, (∀ k, ‖g.coeff k‖ ≤ 1) ∧ ∀ j : ℕ, g.eval (ev1 (nMul F j) (t n)) = ζ ^ j := by
  first | exact @GlobalTheory.ConvSer.exists_intg_polynomial_level | exact GlobalTheory.ConvSer.exists_intg_polynomial_level | (intros; apply GlobalTheory.ConvSer.exists_intg_polynomial_level <;> assumption)
end _root_.GlobalTheory.T
