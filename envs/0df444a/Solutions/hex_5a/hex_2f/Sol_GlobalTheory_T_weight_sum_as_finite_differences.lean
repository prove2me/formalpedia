-- Prove2me | solution 1 for GlobalTheory.T.weight_sum_as_finite_differences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:34:40.541909+00:00
-- url     : https://prove2.me/submissions/6508091d-db08-44fd-85e4-a6483c3aaaf1

import Mathlib
import Definitions.hex_be.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoTailInfiniteProductOne
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_02.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBoundedStatement
import Definitions.hex_43.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoTailInfiniteProductOneStatement
import Theorems.hex_68.hex_cb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_expansion_all_variables_2036f27501e7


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
theorem _root_.solution : ∀ (r l N : ℕ) (w : (Fin r → ℕ) → ℚ), 0 < l → GoodWeight l w →
  ∃ (Q : Type) (_ : Fintype Q) (cs : Q → List (Fin r)) (u : Q → (Fin r → ℕ) → ℚ),
    (∀ q, BddW (u q)) ∧ (∀ q i, (cs q).count i = N ∨ ∀ m, m i ≠ 0 → u q m = 0) ∧
    ∀ g : (Fin r → ℕ) → ℂ, Summable g → ∑' m, (w m : ℂ) * g m = ∑ q, ∑' m, (u q m : ℂ) * DL (cs q) g m := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.expansion_all_variables | exact GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.expansion_all_variables | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.expansion_all_variables <;> assumption)
end _root_.GlobalTheory.T
