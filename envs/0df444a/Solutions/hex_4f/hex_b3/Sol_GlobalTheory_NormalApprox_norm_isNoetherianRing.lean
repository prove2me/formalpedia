-- Prove2me | solution 1 for GlobalTheory.NormalApprox.norm_isNoetherianRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:46.358834+00:00
-- url     : https://prove2.me/submissions/e654ada0-3f2d-4940-89f4-81cf6e6378fa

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
theorem _root_.solution [IsIntegrallyClosed T] : IsNoetherianRing (norm S) := by
  haveI : IsNoetherianRing (gen S) := Algebra.FiniteType.isNoetherianRing ℤ _
  haveI := GlobalTheory.finite_integralClosure_of_essFiniteType_int (gen S)
  haveI : IsNoetherianRing (integralClosure (gen S) (FractionRing (gen S))) :=
    Algebra.FiniteType.isNoetherianRing (gen S) _
  exact isNoetherianRing_of_ringEquiv _ (normEquiv S).symm
end GlobalTheory.NormalApprox
