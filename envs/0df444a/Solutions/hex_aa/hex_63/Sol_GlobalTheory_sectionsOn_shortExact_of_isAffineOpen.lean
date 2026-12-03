-- Prove2me | solution 1 for GlobalTheory.sectionsOn.shortExact_of_isAffineOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:10.437327+00:00
-- url     : https://prove2.me/submissions/4c86dd2a-c2f7-48b2-afe7-9fff9847bc62

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
namespace GlobalTheory
namespace sectionsOn
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (sectionsOn.map R S.f U) ∧
      Function.Exact (sectionsOn.map R S.f U) (sectionsOn.map R S.g U) ∧
      Function.Surjective (sectionsOn.map R S.g U) :=
  sections_shortExact_of_subsingleton (T := X.toPresheafedSpace.carrier)
    (shortExact_toAbSheaf hS) U (cohOn.subsingleton_of_isAffineOpen S.X₁ hU one_pos)
end sectionsOn
end GlobalTheory
