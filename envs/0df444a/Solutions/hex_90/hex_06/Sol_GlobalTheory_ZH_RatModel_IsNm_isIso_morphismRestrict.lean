-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsNm.isIso_morphismRestrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:00.96914+00:00
-- url     : https://prove2.me/submissions/001738bd-60be-40fe-b595-c61917ab2ee2

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedStalkOfRingOn
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Theorems.hex_b2.hex_2f.Thm_GlobalTheory_ZH_isIso_morphismRestrict_of_local_dominant_sections
import Theorems.hex_e5.hex_31.Thm_GlobalTheory_ZH_RatModel_Div_map_mem_O_of_isIntegral
import Theorems.hex_75.hex_1f.Thm_GlobalTheory_ZH_RatModel_IsHom_inducedModelMorphism_comp_structureMap
import Theorems.hex_87.hex_7b.Thm_GlobalTheory_ZH_RatModel_div_genericPoint
import Theorems.hex_44.hex_2e.Thm_GlobalTheory_ZH_RatModel_exists_hom_of_map_ringOn
import Theorems.hex_dd.hex_5f.Thm_GlobalTheory_ZH_RatModel_hom_ext_of_isOpenImmersion
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M M' : RatModel o Ω}
namespace GlobalTheory.ZH.RatModel
namespace IsNm
theorem _root_.solution {J : Type} [Finite J] {u : J → Ω} (h' : M'.IsNm u)
    (hn : ∀ z, IsIntegrallyClosed (M.O z)) {f : M'.Z ⟶ M.Z} (hf : M.IsHom M' (AlgHom.id o Ω) f) (W : M.Z.Opens)
    (hW : ∀ z ∈ W, ∃ i, M.Div u i z) : IsIso (f ∣_ W) := by
  have := M.sep
  have : IsSeparated (f ≫ M.s) := hf.inducedModelMorphism_comp_structureMap.symm ▸ M'.sep
  have : IsSeparated f := IsSeparated.of_comp f M.s
  refine isIso_morphismRestrict_of_local_dominant_sections f W fun z hz => ?_
  obtain ⟨i, hi⟩ := hW z hz
  obtain ⟨U, hU, hD, hR⟩ := h'.2 i hi.1
  obtain ⟨V, hV, hzV, hle⟩ :=
    exists_isAffineOpen_mem_and_subset (U := W ⊓ ⟨_, M.isOpen_setOf_div u i⟩) (x := z) ⟨hz, hi⟩
  obtain ⟨g, hg⟩ := exists_hom_of_map_ringOn (φ := AlgHom.id o Ω) hU
    ⟨genericPoint M'.Z, hD ▸ div_genericPoint hi.1⟩ (V := V) ⟨z, hzV⟩
    fun x hx => mem_ringOn.2 fun w hw =>
      Div.map_mem_O_of_isIntegral (M' := M) (φ := AlgHom.id o Ω) (t := u) (i := i) (z := w) (hle hw).2 ((hR x).1 hx)
  have hp := specMap_valMap_fromSpec hV M.pt (M.top_le_preimage_pt ⟨z, hzV⟩)
  have hid : ∀ {Y : Scheme.{0}} (a : Sp Ω ⟶ Y), spMap (AlgHom.id o Ω).toRingHom ≫ a = a := fun a =>
    (congrArg (· ≫ a) (Spec.map_id _)).trans (Category.id_comp _)
  have hdom : IsDominant (Spec.map (valMap M.pt V (M.top_le_preimage_pt ⟨z, hzV⟩)) ≫ g) := by
    rw [hg, hid]
    infer_instance
  refine ⟨_, hV.fromSpec, inferInstance, g, hV.range_fromSpec ▸ hzV, hV.range_fromSpec ▸ fun w hw => (hle hw).1,
    IsDominant.of_comp (Spec.map (valMap M.pt V (M.top_le_preimage_pt ⟨z, hzV⟩))) g, ?_⟩
  refine hom_ext_of_isOpenImmersion (φ := AlgHom.id o Ω) hV.fromSpec hp ?_ (hp.trans (hid _).symm)
  rw [← Category.assoc, hg, hid]
  exact hf
end IsNm
end GlobalTheory.ZH.RatModel
