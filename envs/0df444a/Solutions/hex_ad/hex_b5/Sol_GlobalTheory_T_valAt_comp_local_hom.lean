-- Prove2me | solution 1 for GlobalTheory.T.valAt_comp_local_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:12.676799+00:00
-- url     : https://prove2.me/submissions/e37ca4e9-a430-4b6b-b1cc-8e8ae860be93

import Mathlib
import Definitions.hex_11.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtCompLocalHom
import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_ef.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtCompLocalHomStatement
import Theorems.hex_6f.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_ChangeRing_valAt_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (R R' : Type) [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (ψ : R →+* R') (z : Spec (CommRingCat.of R) ⟶ X) (a : Ω) (r : R), ValAt ξ z a r → genPt ξ ⤳ centre (Spec.map (CommRingCat.ofHom ψ) ≫ z) → ValAt ξ (Spec.map (CommRingCat.ofHom ψ) ≫ z) a (ψ r) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.ChangeRing.valAt_change | exact GlobalTheory.CompanionTheory.Ar.ChangeRing.valAt_change | (intros; apply GlobalTheory.CompanionTheory.Ar.ChangeRing.valAt_change <;> assumption)
end _root_.GlobalTheory.T
