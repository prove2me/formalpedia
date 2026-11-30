-- Prove2me | solution 1 for GlobalTheory.T.valuative_lift_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:09.822681+00:00
-- url     : https://prove2.me/submissions/b482d049-39eb-4050-abad-4c7fde2f78e1

import Mathlib
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Theorems.hex_15.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_coord_point_extends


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
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type) [Finite κ] (x : κ → Ω), CoordTie ℤ ξ x → ∀ (C : Type) [Field C] (V : ValuationSubring C) (zC : Spec (CommRingCat.of C) ⟶ X), genPt ξ ⤳ centre zC → ∃! z : Spec (CommRingCat.of V) ⟶ X, genPt ξ ⤳ centre z ∧ Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z = zC := by
  first | exact @GlobalTheory.CompanionTheory.Ar.coord_point_extends | exact GlobalTheory.CompanionTheory.Ar.coord_point_extends | (intros; apply GlobalTheory.CompanionTheory.Ar.coord_point_extends <;> assumption)
end _root_.GlobalTheory.T
