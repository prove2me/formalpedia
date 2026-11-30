-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.exists_isHom_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:27:48.258049+00:00
-- url     : https://prove2.me/submissions/6364d8a3-2421-449e-ac52-156cf51549c5

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Theorems.hex_dd.hex_5f.Thm_GlobalTheory_ZH_RatModel_hom_ext_of_isOpenImmersion
import Theorems.hex_44.hex_2e.Thm_GlobalTheory_ZH_RatModel_exists_hom_of_map_ringOn
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_ZH_RatModel_ringOn_anti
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution (h : ∀ z : M'.Z, ∃ (V : M'.Z.Opens) (U : M.Z.Opens), z ∈ V ∧ IsAffineOpen U ∧
    (U : Set M.Z).Nonempty ∧ ∀ x ∈ M.ringOn U, φ x ∈ M'.ringOn V) : ∃ f, M.IsHom M' φ f := by
  have h' : ∀ z : M'.Z, ∃ (V : M'.Z.Opens) (_ : IsAffineOpen V) (hz : z ∈ V) (g : Spec Γ(M'.Z, V) ⟶ M.Z),
      Spec.map (valMap M'.pt V (M'.top_le_preimage_pt ⟨z, hz⟩)) ≫ g = spMap φ.toRingHom ≫ M.pt := fun z => by
    obtain ⟨V, U, hz, hU, hne, H⟩ := h z
    obtain ⟨W, hW, hzW, hle⟩ := exists_isAffineOpen_mem_and_subset hz
    exact ⟨W, hW, hzW, exists_hom_of_map_ringOn hU hne ⟨z, hzW⟩ fun x hx => ringOn_anti hle (H x hx)⟩
  choose V hV hz g hg using h'
  have hp := fun z => specMap_valMap_fromSpec (hV z) M'.pt (M'.top_le_preimage_pt ⟨z, hz z⟩)
  let 𝒰 : M'.Z.OpenCover := Scheme.Cover.mkOfCovers M'.Z (fun z => Spec Γ(M'.Z, V z)) (fun z => (hV z).fromSpec)
    fun z => by
      have : z ∈ Set.range (hV z).fromSpec := (hV z).range_fromSpec ▸ hz z
      exact ⟨z, this⟩
  have hc : ∀ z w, pullback.fst (hV z).fromSpec (hV w).fromSpec ≫ g z =
      pullback.snd (hV z).fromSpec (hV w).fromSpec ≫ g w := fun z w =>
    hom_ext_of_isOpenImmersion (φ := φ) (pullback.fst _ _ ≫ (hV z).fromSpec)
      (p := pullback.lift _ _ ((hp z).trans (hp w).symm))
      (by rw [pullback.lift_fst_assoc, hp]) (by rw [pullback.lift_fst_assoc, hg])
      (by rw [pullback.lift_snd_assoc, hg])
  refine ⟨𝒰.glueMorphisms g hc, ?_⟩
  have e : (hV (genericPoint M'.Z)).fromSpec ≫ 𝒰.glueMorphisms g hc = g _ := 𝒰.ι_glueMorphisms g hc _
  unfold IsHom
  rw [← hg (genericPoint M'.Z), ← e, ← Category.assoc, hp]
end GlobalTheory.ZH.RatModel
