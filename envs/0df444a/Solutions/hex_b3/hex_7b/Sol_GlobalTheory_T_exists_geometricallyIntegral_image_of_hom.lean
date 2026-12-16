-- Prove2me | solution 1 for GlobalTheory.T.exists_geometricallyIntegral_image_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:55:12.627712+00:00
-- url     : https://prove2.me/submissions/e051594f-eb50-4eaf-8f04-9cb62fa20ff3

import Mathlib
import Definitions.hex_bb.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeometricallyIntegralImageOfHom
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeometricallyIntegralImageOfHomStatement
import Theorems.hex_75.hex_62.Thm_GlobalTheory_AV_AbVar_exists_image_geometricallyIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), ∃ (Z : Over (Sp K)) (p : A.X ⟶ Z) (i : Z ⟶ B.X), p ≫ i = f.hom ∧ Surjective p.left ∧ IsClosedImmersion i.left ∧ GeometricallyIntegral Z.hom := by
  first | (exact @GlobalTheory.AV.AbVar.exists_image_geometricallyIntegral) | (exact GlobalTheory.AV.AbVar.exists_image_geometricallyIntegral) | (intros; apply GlobalTheory.AV.AbVar.exists_image_geometricallyIntegral  <;> assumption)
end _root_.GlobalTheory.T
