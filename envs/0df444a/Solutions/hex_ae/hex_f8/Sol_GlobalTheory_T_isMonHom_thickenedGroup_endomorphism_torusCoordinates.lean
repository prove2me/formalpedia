-- Prove2me | solution 1 for GlobalTheory.T.isMonHom_thickenedGroup_endomorphism_torusCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:39.583497+00:00
-- url     : https://prove2.me/submissions/78ea33ee-b20a-4e16-9b89-8b388e1c7ff1

import Mathlib
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomThickenedGroupEndomorphismTorusCoordinat
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_b8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomThickenedGroupEndomorphismTorusCoordinatStatement
import Theorems.hex_6e.hex_f5.Thm_GlobalTheory_Mum_EndThick_isMonHom_of_isCoordEnd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum.EndThick
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (a a' : D.P.A ⟶ D.P.A) [IsMonHom a] [IsMonHom a'] (h' : D.X →+ D.X), (∀ χ, D.c (h' χ) = D.c χ ≫ a') → ∀ (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A a' a) rosatiε)), u.IsGen → LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L) → ∀ (F : thickObj R I e G ⟶ thickObj R I e G), IsCoordEnd g a a' h' u F → IsMonHom F := by
  first | exact @GlobalTheory.Mum.EndThick.isMonHom_of_isCoordEnd | exact GlobalTheory.Mum.EndThick.isMonHom_of_isCoordEnd | (intros; apply GlobalTheory.Mum.EndThick.isMonHom_of_isCoordEnd <;> assumption)
end _root_.GlobalTheory.T
