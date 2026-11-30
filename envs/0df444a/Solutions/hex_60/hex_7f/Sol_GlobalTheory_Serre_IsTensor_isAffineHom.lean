-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.isAffineHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:42:08.167432+00:00
-- url     : https://prove2.me/submissions/87d19558-98ae-4554-be42-cce2a4bb373a

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Theorems.hex_41.hex_36.Thm_GlobalTheory_Retract_isAffineHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
open GlobalTheory.Serre.IsTensor
variable {O : Type} [CommRing O] {G H : Over S} [GrpObj G] [GrpObj H] [IsCommMonObj G]
  [IsCommMonObj H] {a : OAct O G} {b : OAct O H} {M : Type} [AddCommGroup M] [Module O M]
  (h : IsTensor H b G a M)
variable [Module.Finite O M] [Module.Projective O M]
include h
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution [hG : IsAffineHom G.hom] : IsAffineHom H.hom :=
  haveI : MorphismProperty.IsStableUnderComposition @IsAffineHom.{0} :=
    ⟨fun _ _ _ _ ↦ inferInstance⟩
  h.property @IsAffineHom inferInstance
    (fun h₁ h₂ _ ↦ GlobalTheory.Retract.isAffineHom h₁ h₂) hG
end GlobalTheory.Serre.IsTensor
