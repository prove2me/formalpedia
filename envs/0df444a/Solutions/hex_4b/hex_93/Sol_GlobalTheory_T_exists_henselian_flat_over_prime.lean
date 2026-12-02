-- Prove2me | solution 1 for GlobalTheory.T.exists_henselian_flat_over_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:19:02.509119+00:00
-- url     : https://prove2.me/submissions/73d51cc9-0486-4ee9-b333-c33eaf17486e

import Mathlib
import Definitions.hex_71.hex_26.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsHenselianFlatOverPrime
import Mathlib
import Definitions.hex_a5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsHenselianFlatOverPrimeStatement
import Theorems.hex_c5.hex_34.Thm_GlobalTheory_CompanionTheory_CommAlg_exists_flat_henselian_normal_over_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime], ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : HenselianLocalRing R') (_ : Algebra R R'), IsIntegrallyClosed R' ∧ Module.Flat R R' ∧ (IsLocalRing.maximalIdeal R').comap (algebraMap R R') = P := by
  first | exact @GlobalTheory.CompanionTheory.CommAlg.exists_flat_henselian_normal_over_prime | exact GlobalTheory.CompanionTheory.CommAlg.exists_flat_henselian_normal_over_prime | (intros; apply GlobalTheory.CompanionTheory.CommAlg.exists_flat_henselian_normal_over_prime <;> assumption)
end _root_.GlobalTheory.T
