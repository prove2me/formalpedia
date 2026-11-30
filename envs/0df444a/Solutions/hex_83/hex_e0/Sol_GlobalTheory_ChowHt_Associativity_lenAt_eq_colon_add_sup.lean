-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.lenAt_eq_colon_add_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:52.705804+00:00
-- url     : https://prove2.me/submissions/24c8cf96-4883-4281-944a-6a9fb671eca1

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
import Theorems.hex_f8.hex_e0.Thm_GlobalTheory_ChowHt_Associativity_localLength_eq_colon_add_sup
import Theorems.hex_81.hex_ae.Thm_GlobalTheory_ChowHt_Associativity_lenAt_of_isPrime
import Theorems.hex_16.hex_48.Thm_GlobalTheory_ChowHt_Associativity_localLength_ne_top_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution [IsNoetherianRing R] {J I Q : Ideal R}
    (hQ : Q ∈ J.minimalPrimes) (hJ : J ≤ I) (f : R) :
    lenAt I Q = lenAt (Submodule.colon I {f}) Q + lenAt (I ⊔ Ideal.span {f}) Q := by
  haveI : Q.IsPrime := hQ.1.1
  have hc : J ≤ Submodule.colon I {f} := fun x hx => Submodule.mem_colon_singleton.2 (by
    rw [smul_eq_mul]; exact I.mul_mem_right _ (hJ hx))
  rw [lenAt_of_isPrime, lenAt_of_isPrime, lenAt_of_isPrime, localLength_eq_colon_add_sup I Q f,
    ENat.toNat_add (localLength_ne_top_of_le hQ hc)
      (localLength_ne_top_of_le hQ (hJ.trans le_sup_left))]
end GlobalTheory.ChowHt.Associativity
