-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_coneWeight_int_be53cab4f859
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:57.963366+00:00
-- url     : https://prove2.me/submissions/5ee6a2e7-9d70-4592-992a-6a3c390706e0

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
theorem _root_.solution {F : Type} [Field F] [NumberField F] {r : ℕ} (l : ℕ) (A : Ideal (𝓞 F)) (y : 𝓞 F)
    (v : Fin r → 𝓞 F) (m : Fin r → ℕ) : ∃ z : ℤ, coneWeight l A y v m = z := by
  unfold coneWeight
  split_ifs
  · exact ⟨(l : ℤ) - 1, by push_cast; ring⟩
  · exact ⟨-1, by push_cast; ring⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Integrality
