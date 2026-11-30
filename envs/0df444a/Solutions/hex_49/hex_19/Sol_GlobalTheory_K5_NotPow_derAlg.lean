-- Prove2me | solution 1 for GlobalTheory.K5.NotPow.derAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:11.715596+00:00
-- url     : https://prove2.me/submissions/42c11795-48ec-4b44-ba0d-0d938ba6e737

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_2a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQDerivationCompletionZpStatement
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationExtendPadicLaurentToClosureStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationEqZeroOfIsAlgebraicOverPadicIntegersStatement
import Definitions.hex_f0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegersStatement
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulLinearIndependentAlgebraicOverPadicInteStatement
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrimeStatement
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurentStatement
import Definitions.hex_79.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QNotPthPowInClosureAlgebraicPadicInt
import Theorems.hex_3f.hex_33.Thm_GlobalTheory_T_derivation_eq_zero_of_isAlgebraicOverPadicIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.NotPow
namespace GlobalTheory.K5.NotPow
theorem _root_.solution (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (h : IsClo p Ω)
    (E : Derivation ℤ Ω Ω) (hE : ∀ r : ℤ_[p], E (algebraMap (O0 p) Ω (algebraMap ℤ_[p] (O0 p) r)) = 0) :
    ∀ x : Ω, IsAlgZp p x → E x = 0 := GlobalTheory.T.derivation_eq_zero_of_isAlgebraicOverPadicIntegers p Ω h E hE
end GlobalTheory.K5.NotPow
