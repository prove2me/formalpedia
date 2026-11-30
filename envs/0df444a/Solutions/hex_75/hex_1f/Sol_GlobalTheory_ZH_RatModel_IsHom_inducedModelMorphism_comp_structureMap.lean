-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.inducedModelMorphism_comp_structureMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:00:18.409092+00:00
-- url     : https://prove2.me/submissions/c51f640c-51ea-4938-a539-17a501a2c3b9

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
variable (M)
variable {M}
variable {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'} {f : M'.Z ⟶ M.Z}
namespace GlobalTheory.ZH.RatModel
namespace IsHom
theorem _root_.solution (hf : M.IsHom M' φ f) : f ≫ M.s = M'.s := by
  have hf' : M'.pt ≫ f = spMap φ.toRingHom ≫ M.pt := hf
  refine ext_of_isDominant M'.pt ?_
  rw [reassoc_of% hf', M.pt_s, M'.pt_s, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) φ.comp_algebraMap
end IsHom
end GlobalTheory.ZH.RatModel
