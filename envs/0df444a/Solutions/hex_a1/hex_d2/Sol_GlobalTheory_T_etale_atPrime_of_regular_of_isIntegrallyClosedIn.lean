-- Prove2me | solution 1 for GlobalTheory.T.etale_atPrime_of_regular_of_isIntegrallyClosedIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:35:22.15774+00:00
-- url     : https://prove2.me/submissions/a6d85349-4ee3-4f16-86ee-30cfd3bb4c59

import Mathlib
import Definitions.hex_51.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn
import Mathlib
import Definitions.hex_d2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedInStatement
import Theorems.hex_9b.hex_08.Thm_GlobalTheory_PurityLoc_etale_atPrime_of_isIntegrallyClosedIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R C : Type) [CommRing R] [IsDomain R] [CommRing C] [Algebra R C] [Module.Finite R C],
    IsIntegrallyClosedIn C (Localization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R))) →
    ∀ (P : Ideal R) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P) →
    (∀ (P' : Ideal R) [P'.IsPrime], P' ≤ P → P'.height ≤ 1 →
      Algebra.Etale (Localization.AtPrime P') (TensorProduct R (Localization.AtPrime P') C)) →
    Algebra.Etale (Localization.AtPrime P) (TensorProduct R (Localization.AtPrime P) C) := by
  first | (exact @GlobalTheory.PurityLoc.etale_atPrime_of_isIntegrallyClosedIn) | (exact GlobalTheory.PurityLoc.etale_atPrime_of_isIntegrallyClosedIn) | (intros; apply GlobalTheory.PurityLoc.etale_atPrime_of_isIntegrallyClosedIn  <;> assumption)
end _root_.GlobalTheory.T
