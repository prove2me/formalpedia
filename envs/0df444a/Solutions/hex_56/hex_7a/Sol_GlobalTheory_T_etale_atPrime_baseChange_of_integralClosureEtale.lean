-- Prove2me | solution 1 for GlobalTheory.T.etale_atPrime_baseChange_of_integralClosureEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:16.955496+00:00
-- url     : https://prove2.me/submissions/dfe17094-71d8-4f4a-a705-ab2fc37afdc1

import Mathlib
import Definitions.hex_fd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeBaseChangeOfIntegralClosureEtale
import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_ea.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeBaseChangeOfIntegralClosureEtaleStatement
import Theorems.hex_92.hex_c2.Thm_GlobalTheory_KeyOriginEnlarge_closureEtaleAt_comap_baseChange_atPrime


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
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth GlobalTheory.KeyOriginBC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A R R₁ DA : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing R₁]
    [CommRing DA] [Algebra (GenFib A R) DA] (κ : R →+* R₁) (P₁ : Ideal R₁) [P₁.IsPrime],
    GlobalTheory.KeyOriginEnlarge.ClosureEtaleAt A R DA (P₁.comap κ) →
    letI := closureAlg A R DA
    letI : Algebra R (Localization.AtPrime P₁) :=
      ((algebraMap R₁ (Localization.AtPrime P₁)).comp κ).toAlgebra
    Algebra.Etale (Localization.AtPrime P₁) (Localization.AtPrime P₁ ⊗[R] closure A R DA) := by
  first | (exact @GlobalTheory.KeyOriginEnlarge.closureEtaleAt_comap_baseChange_atPrime) | (exact GlobalTheory.KeyOriginEnlarge.closureEtaleAt_comap_baseChange_atPrime) | (intros; apply GlobalTheory.KeyOriginEnlarge.closureEtaleAt_comap_baseChange_atPrime <;> assumption)
end _root_.GlobalTheory.T
