-- Prove2me | solution 1 for GlobalTheory.T.killsOver_square_zero_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:06:20.208422+00:00
-- url     : https://prove2.me/submissions/e8441127-d585-413d-8aa0-95f7982a9710

import Mathlib
import Definitions.hex_7e.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverSquareZeroLift
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_d3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverSquareZeroLiftStatement
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_killsOver_of_sq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (X : Type) [AddCommGroup X] (u : splitTorus S X ⟶ G) [IsMonHom u] (Y : AddSubgroup X) (B : Type) [CommRing B] [IsLocalRing B] (b : Sp B ⟶ S) (I : Ideal B), I ^ 2 = ⊥ → KillsOver u Y (spMap (Ideal.Quotient.mk I) ≫ b) → KillsOver u Y b := by
  first | exact @GlobalTheory.CompanionTheory.Ar.killsOver_of_sq_zero | exact GlobalTheory.CompanionTheory.Ar.killsOver_of_sq_zero | (intros; apply GlobalTheory.CompanionTheory.Ar.killsOver_of_sq_zero <;> assumption)
end _root_.GlobalTheory.T
