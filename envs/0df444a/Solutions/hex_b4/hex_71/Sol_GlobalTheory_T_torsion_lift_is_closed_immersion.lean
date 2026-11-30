-- Prove2me | solution 1 for GlobalTheory.T.torsion_lift_is_closed_immersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:58.392544+00:00
-- url     : https://prove2.me/submissions/5877ccd3-5a3d-4d70-b98f-f959809c6cc6

import Mathlib
import Definitions.hex_b9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersion
import Mathlib
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Theorems.hex_13.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_BT_isClosedImmersion_torsion_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} (G : Over X) [GrpObj G] [IsSeparated G.hom] (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] (Γ : QFGroup R T) (x : Spec (CommRingCat.of R) ⟶ X) (N : ℕ) (i : Γ.G.left ⟶ G.left) (h : Γ.IsTorsionAlong G x N i), IsClosedImmersion (pullback.lift i Γ.G.hom h.isOver : Γ.G.left ⟶ pullback G.hom x) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.isClosedImmersion_torsion_lift | exact GlobalTheory.CompanionTheory.Ar.BT.isClosedImmersion_torsion_lift | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.isClosedImmersion_torsion_lift <;> assumption)
end _root_.GlobalTheory.T
