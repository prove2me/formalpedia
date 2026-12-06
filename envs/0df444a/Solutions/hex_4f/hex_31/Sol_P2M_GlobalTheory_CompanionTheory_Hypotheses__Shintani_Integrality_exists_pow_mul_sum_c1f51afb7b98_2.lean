-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_exists_pow_mul_sum_c1f51afb7b98
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:09.362744+00:00
-- url     : https://prove2.me/submissions/f96155ca-bd1a-4b50-88ab-ca872ffae54e

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_2d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuationAlt
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Definitions.hex_40.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZetaSpecialValueDenominatorBoundStatement
import Definitions.hex_30.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassPartialZetaIntegrality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Integrality
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Integrality
theorem _root_.solution {J : Type} (S : Finset J) (l : ℕ) (q : J → ℚ) (K : J → ℕ) (z : J → ℤ)
    (h : ∀ j, (l : ℚ) ^ K j * q j = z j) : ∃ (K' : ℕ) (Z : ℤ), (l : ℚ) ^ K' * ∑ j ∈ S, q j = Z := by
  refine ⟨∑ j ∈ S, K j, ∑ j ∈ S, (l : ℤ) ^ (∑ i ∈ S, K i - K j) * z j, ?_⟩
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hle : K j ≤ ∑ i ∈ S, K i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  rw [← h j, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Integrality
