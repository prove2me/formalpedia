-- Prove2me | solution 1 for GlobalTheory.T.exists_normal_local_domain_over_henselian_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:45:02.168362+00:00
-- url     : https://prove2.me/submissions/35fa48ed-386d-4af2-91e8-128504ac39ae

import Mathlib
import Definitions.hex_29.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalDomainOverHenselianPrime
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_00.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalDomainOverHenselianPrimeStatement
import Theorems.hex_e1.hex_45.Thm_GlobalTheory_NormalLocal_exists_normal_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [HenselianLocalRing A] (𝔭 : Ideal A) [𝔭.IsPrime],
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsIntegrallyClosed S) (_ : IsLocalRing S) (f : A →+* S), f.IsIntegral ∧ RingHom.ker f = 𝔭 := by
  first | (exact @GlobalTheory.NormalLocal.exists_normal_local) | (exact GlobalTheory.NormalLocal.exists_normal_local) | (intros; apply GlobalTheory.NormalLocal.exists_normal_local  <;> assumption)
end _root_.GlobalTheory.T
