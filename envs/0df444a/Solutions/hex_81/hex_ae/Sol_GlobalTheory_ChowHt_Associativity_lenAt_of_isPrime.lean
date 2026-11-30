-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.lenAt_of_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:07:31.304475+00:00
-- url     : https://prove2.me/submissions/774fb2b6-acf5-45d4-a451-c8a317158b0a

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents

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
theorem _root_.solution (I Q : Ideal R) [h : Q.IsPrime] : lenAt I Q = (localLength I Q).toNat := by
  rw [lenAt, dif_pos h]
end GlobalTheory.ChowHt.Associativity
