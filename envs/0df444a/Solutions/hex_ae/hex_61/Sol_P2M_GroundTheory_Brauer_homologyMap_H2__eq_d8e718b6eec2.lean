-- Prove2me | solution 1 for P2M_GroundTheory_Brauer_homologyMap_H2__eq_d8e718b6eec2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:35.580495+00:00
-- url     : https://prove2.me/submissions/7032925c-ea35-480f-b4fb-19bc7f9d6eb8

import Mathlib
import Definitions.hex_d9.hex_b5.Def_GroundTheory_Brauer_AbsoluteGalois
import Definitions.hex_02.hex_97.Def_GroundTheory_Brauer_BaseChangeCentralizer
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
import Theorems.hex_d6.hex_15.Thm_P2M_GroundTheory_Brauer_homologyMap_H2__b9b54a63e471

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open CategoryTheory groupCohomology GroundTheory.ProfCoh
universe u
variable {k : Type u} [CommRing k] {H : Type u} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {B : Rep.{u} k H} [IsDiscreteRep B]
namespace GroundTheory.Brauer
theorem _root_.solution {G₁ G₂ : Type u} [Group G₁] [Group G₂] {A₁ : Rep.{u} k G₁}
    {A₂ : Rep.{u} k G₂} (F₁ : inhomogeneousCochains A₁ ⟶ cochainsComplex B)
    (F₂ : inhomogeneousCochains A₂ ⟶ cochainsComplex B) (c₁ : cocycles₂ A₁) (c₂ : cocycles₂ A₂)
    (h : ((cochainsComplexι B).f 2).hom ((F₁.f 2).hom ((cochainsIso₂ A₁).inv.hom c₁)) =
      ((cochainsComplexι B).f 2).hom ((F₂.f 2).hom ((cochainsIso₂ A₂).inv.hom c₂))) :
    (HomologicalComplex.homologyMap F₁ 2).hom (H2π A₁ c₁) =
      (HomologicalComplex.homologyMap F₂ 2).hom (H2π A₂ c₂) := by
  rw [homologyMap_H2π, homologyMap_H2π]
  congr 1
  apply (ModuleCat.mono_iff_injective ((cochainsComplex B).iCycles 2)).1 inferInstance
  have hi : ∀ {G : Type u} [Group G] {A : Rep.{u} k G}
      (F : inhomogeneousCochains A ⟶ cochainsComplex B) (c : cocycles₂ A),
      ((cochainsComplex B).iCycles 2).hom ((HomologicalComplex.cyclesMap F 2).hom
        ((isoCocycles₂ A).inv.hom c)) = (F.f 2).hom ((cochainsIso₂ A).inv.hom c) := by
    intro G _ A F c
    change ((HomologicalComplex.cyclesMap F 2 ≫ (cochainsComplex B).iCycles 2).hom
      ((isoCocycles₂ A).inv.hom c)) = _
    rw [HomologicalComplex.cyclesMap_i]
    change (F.f 2).hom ((((isoCocycles₂ A).inv ≫ iCocycles A 2)).hom c) = _
    rw [isoCocycles₂_inv_comp_iCocycles]
    rfl
  rw [hi, hi]
  exact (ModuleCat.mono_iff_injective ((cochainsComplexι B).f 2)).1 inferInstance h
end GroundTheory.Brauer
