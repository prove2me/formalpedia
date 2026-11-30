-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.epi_toSheaf_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:57:29.205884+00:00
-- url     : https://prove2.me/submissions/2fd3c6e7-005a-450d-92fd-a687ae006e89

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {M N : SheafOfModules.{u} X.ringCatSheaf} (φ : M ⟶ N) [Epi φ] :
    Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) := by
  let adj := PresheafOfModules.sheafificationAdjunction
    (J := Opens.grothendieckTopology X) (𝟙 X.ringCatSheaf.obj)
  let a := PresheafOfModules.sheafification (J := Opens.grothendieckTopology X)
    (𝟙 X.ringCatSheaf.obj)
  let G := SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
  let φ₀ := G.map φ
  have hnat : a.map φ₀ ≫ adj.counit.app N = adj.counit.app M ≫ φ := adj.counit.naturality φ
  have h₁ : Epi (a.map φ₀) := by
    have : a.map φ₀ = adj.counit.app M ≫ φ ≫ inv (adj.counit.app N) := by
      rw [← reassoc_of% hnat, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have hfac : a.map φ₀ = a.map (factorThruImage φ₀) ≫ a.map (image.ι φ₀) := by
    rw [← a.map_comp, image.fac]
  have h₂ : Epi (a.map (image.ι φ₀)) := by
    rw [hfac] at h₁
    exact epi_of_epi (a.map (factorThruImage φ₀)) _
  have h₃ : IsIso (a.map (image.ι φ₀)) := isIso_of_mono_of_epi _
  have h₄ : Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map (a.map φ₀)) := by
    rw [hfac, Functor.map_comp]
    have : Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map (a.map (factorThruImage φ₀))) := by
      have e₁ : Epi ((PresheafOfModules.toPresheaf _).map (factorThruImage φ₀)) := by
        apply NatTrans.epi_of_epi_app
      change Epi ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
        ((PresheafOfModules.toPresheaf _).map (factorThruImage φ₀)))
      exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_epi _
    infer_instance
  have : (SheafOfModules.toSheaf X.ringCatSheaf).map φ =
      inv ((SheafOfModules.toSheaf X.ringCatSheaf).map (adj.counit.app M)) ≫
        (SheafOfModules.toSheaf X.ringCatSheaf).map (a.map φ₀) ≫
          (SheafOfModules.toSheaf X.ringCatSheaf).map (adj.counit.app N) := by
    rw [← Functor.map_comp, hnat, Functor.map_comp, IsIso.inv_hom_id_assoc]
  rw [this]
  infer_instance
end GroundTheory.Arith.SchemeCoh
