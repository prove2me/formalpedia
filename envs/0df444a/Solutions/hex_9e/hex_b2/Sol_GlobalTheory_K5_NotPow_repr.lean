-- Prove2me | solution 1 for GlobalTheory.K5.NotPow.repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:30:12.123296+00:00
-- url     : https://prove2.me/submissions/dd963a3b-2976-4382-8506-05036ed1f462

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
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_T_exists_mul_linearIndependent_algebraicOverPadicIntegers
import Theorems.hex_42.hex_70.Thm_GlobalTheory_T_exists_mul_mem_span_algebraicOverPadicIntegers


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
theorem _root_.solution (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (h : IsClo p Ω) :
    ∀ b ∈ Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ {x | IsAlgZp p x}),
    ∃ (n : ℕ) (a : Fin n → Ω) (f : Fin n → O0 p) (g : O0 p), (∀ i, IsAlgZp p (a i)) ∧
      LinearIndependent (O0 p) a ∧ g ≠ 0 ∧
      algebraMap (O0 p) Ω g * b = ∑ i, algebraMap (O0 p) Ω (f i) * a i := by
  intro b hb
  obtain ⟨g₁, hg₁, hy⟩ := GlobalTheory.T.exists_mul_mem_span_algebraicOverPadicIntegers p Ω h b hb
  obtain ⟨n, a, f, g₂, ha, hli, hg₂, he⟩ := GlobalTheory.T.exists_mul_linearIndependent_algebraicOverPadicIntegers p Ω h _ hy
  refine ⟨n, a, f, g₂ * g₁, ha, hli, mul_ne_zero hg₂ hg₁, ?_⟩
  rw [map_mul, mul_assoc, he]
end GlobalTheory.K5.NotPow
