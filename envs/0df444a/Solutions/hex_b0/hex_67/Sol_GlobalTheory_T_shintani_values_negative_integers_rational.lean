-- Prove2me | solution 1 for GlobalTheory.T.shintani_values_negative_integers_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:03:32.554846+00:00
-- url     : https://prove2.me/submissions/a99b60b9-99f4-45f5-aad6-6a0d45b075bb

import Mathlib
import Definitions.hex_df.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationDecompositionFiniteDifferences
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_74.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeValuesNegativeIntegerRationalStatement
import Definitions.hex_a8.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeTilingBySignRegionsStatement
import Definitions.hex_81.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationDecompositionFiniteDifferencesStatement
import Theorems.hex_1a.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_series_value_rational_a06e6e5ba2c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (u : (Fin r → ℕ) → ℚ) (cs : List (Fin r)) (N p : ℕ), Fintype.card ι * p < N →
  (∀ i, cs.count i = N ∨ ∀ m, m i ≠ 0 → u m = 0) →
  (∀ m : Fin r → ℕ, ∃ q : ℚ, ∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p = (q : ℝ)) →
  ∃ q : ℚ, ∑' m, (u m : ℂ) * DL cs (coneTerm a b (-(p : ℂ))) m = (q : ℂ) := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.series_value_rational | exact GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.series_value_rational | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.series_value_rational <;> assumption)
end _root_.GlobalTheory.T
