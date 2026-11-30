-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:59:40.030524+00:00
-- url     : https://prove2.me/submissions/6aa1622d-27d4-4d3e-8994-776e7f5958e5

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
theorem _root_.solution {Ω'' : Type} [Field Ω''] [Algebra o Ω''] {M'' : RatModel o Ω''} {ψ : Ω' →ₐ[o] Ω''}
    {g : M''.Z ⟶ M'.Z} (hf : M.IsHom M' φ f) (hg : M'.IsHom M'' ψ g) : M.IsHom M'' (ψ.comp φ) (g ≫ f) := by
  have hf' : M'.pt ≫ f = spMap φ.toRingHom ≫ M.pt := hf
  have hg' : M''.pt ≫ g = spMap ψ.toRingHom ≫ M'.pt := hg
  show M''.pt ≫ g ≫ f = Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom) ≫ M.pt
  have e : (ψ.comp φ).toRingHom = ψ.toRingHom.comp φ.toRingHom := rfl
  rw [e, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← hf', ← Category.assoc, ← Category.assoc, hg']
end IsHom
end GlobalTheory.ZH.RatModel
