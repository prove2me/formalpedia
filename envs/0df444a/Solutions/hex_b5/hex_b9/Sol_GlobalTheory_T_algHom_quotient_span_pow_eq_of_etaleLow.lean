-- Prove2me | solution 1 for GlobalTheory.T.algHom_quotient_span_pow_eq_of_etaleLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:55:41.50091+00:00
-- url     : https://prove2.me/submissions/5fac0632-82c9-4a93-b490-083a1e051e87

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomQuotientSpanPowEqOfEtaleLow
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfullyFlatAdicCompletionSpan
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomQuotientSpanPowEqOfEtaleLowStatement
import Theorems.hex_74.hex_5a.Thm_GlobalTheory_GoodEtaleSection_algHom_quot_eq_of_etaleLow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A R C : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [CommRing C] [Algebra R C] (ρ : R →+* A), ρ.comp (algebraMap A R) = RingHom.id A →
    ∀ t : R, RingHom.ker ρ = Ideal.span {t} → t ∈ nonZeroDivisors R →
    GlobalTheory.GoodEtale.EtaleLow A R C →
    ∀ (n : ℕ) (f f' : C →ₐ[R] R ⧸ Ideal.span {t} ^ n),
      (∀ c : C, f c - f' c ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {t} ^ n) t}) → f = f' := by
  first | (exact @GlobalTheory.GoodEtaleSection.algHom_quot_eq_of_etaleLow) | (exact GlobalTheory.GoodEtaleSection.algHom_quot_eq_of_etaleLow) | (intros; apply GlobalTheory.GoodEtaleSection.algHom_quot_eq_of_etaleLow  <;> assumption)
end _root_.GlobalTheory.T
