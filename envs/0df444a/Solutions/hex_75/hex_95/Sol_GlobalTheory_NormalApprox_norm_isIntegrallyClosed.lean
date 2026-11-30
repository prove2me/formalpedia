-- Prove2me | solution 1 for GlobalTheory.NormalApprox.norm_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:06:57.77531+00:00
-- url     : https://prove2.me/submissions/651e5e10-4971-45dc-8c88-41c506019580

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T] (S : Finset T)
namespace GlobalTheory.NormalApprox
theorem _root_.solution [IsIntegrallyClosed T] : IsIntegrallyClosed (norm S) := by
  haveI : IsIntegrallyClosed (integralClosure (gen S) (FractionRing (gen S))) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing (gen S))
  exact IsIntegrallyClosed.of_equiv (normEquiv S).symm
end GlobalTheory.NormalApprox
