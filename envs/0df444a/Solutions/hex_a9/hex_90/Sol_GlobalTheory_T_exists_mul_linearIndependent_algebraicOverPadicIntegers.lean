-- Prove2me | solution 1 for GlobalTheory.T.exists_mul_linearIndependent_algebraicOverPadicIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:30.562796+00:00
-- url     : https://prove2.me/submissions/78a26db0-02f5-49dc-b1af-fc991e65221f

import Mathlib
import Definitions.hex_4b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulLinearIndependentAlgebraicOverPadicInte
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulLinearIndependentAlgebraicOverPadicInteStatement
import Theorems.hex_ef.hex_76.Thm_GlobalTheory_K5_algSpan_reprInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ y ∈ Submodule.span (O0 p) {x : Ω | IsAlgZp p x},
    ∃ (n : ℕ) (a : Fin n → Ω) (f : Fin n → O0 p) (g : O0 p), (∀ i, IsAlgZp p (a i)) ∧
      LinearIndependent (O0 p) a ∧ g ≠ 0 ∧
      algebraMap (O0 p) Ω g * y = ∑ i, algebraMap (O0 p) Ω (f i) * a i := by
  first | exact @GlobalTheory.K5.algSpan_reprInd | exact GlobalTheory.K5.algSpan_reprInd | (intros; apply GlobalTheory.K5.algSpan_reprInd <;> assumption)
end _root_.GlobalTheory.T
