-- Prove2me | solution 1 for GlobalTheory.T.exists_point_localization_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:12:52.281233+00:00
-- url     : https://prove2.me/submissions/75a1eee7-4db9-4080-b43c-ea90b1cc675a

import Mathlib
import Definitions.hex_d1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPointLocalizationPrime
import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_e0.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPointLocalizationPrimeStatement
import Theorems.hex_36.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_regAt_prime_generisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X), IsCptGen ξ → ∀ (p : Cpt ξ) (I : Ideal (regAt ξ p)), I.IsPrime → ∃ q : Cpt ξ, q.1 ⤳ p.1 ∧ ∀ a : Ω, a ∈ regAt ξ q ↔ ∃ s : regAt ξ p, s ∉ I ∧ (s : Ω) * a ∈ regAt ξ p := by
  first | exact @GlobalTheory.CompanionTheory.Ar.regAt_prime_generisation | exact GlobalTheory.CompanionTheory.Ar.regAt_prime_generisation | (intros; apply GlobalTheory.CompanionTheory.Ar.regAt_prime_generisation <;> assumption)
end _root_.GlobalTheory.T
