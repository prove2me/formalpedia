-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.isUnit_valLoc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:10.595006+00:00
-- url     : https://prove2.me/submissions/0fe8e09b-233a-4915-99e5-bc1b946e5e7b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
attribute [instance] RatModel.integral
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
variable {M}
variable (M)
variable {M}
variable (M)
variable {M}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {C : Type} [CommRing C] [IsLocalRing C] (y : Sp C ⟶ M.Z) {z : M.Z}
    (h : y (IsLocalRing.closedPoint C) = z) (x : M.O z) :
    IsUnit (valLoc y z (h ▸ specializes_rfl) x) ↔ IsUnit x := by
  subst h
  have e1 : ∀ p : y (IsLocalRing.closedPoint C) ⤳ y (IsLocalRing.closedPoint C),
      M.Z.presheaf.stalkSpecializes p = 𝟙 _ := fun _ => M.Z.presheaf.stalkSpecializes_refl _
  constructor
  · intro ha
    simp only [valLoc, e1, Category.id_comp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom] at ha
    have hu := (isUnit_map_iff (Scheme.stalkClosedPointTo (R := CommRingCat.of C) y).hom _).1 ha
    simpa using hu.map (M.stalkEquiv _)
  · intro ha
    exact ha.map _
end GlobalTheory.ZH.RatModel
