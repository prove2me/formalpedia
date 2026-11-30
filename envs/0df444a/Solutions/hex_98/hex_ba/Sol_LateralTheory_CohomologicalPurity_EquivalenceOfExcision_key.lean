-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.EquivalenceOfExcision.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:07.943492+00:00
-- url     : https://prove2.me/submissions/786aafc8-5c86-444a-965d-64c8f3533473

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
import Theorems.hex_98.hex_e9.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_hki
import Theorems.hex_f8.hex_9f.Thm_P2M_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_hkc__76d73e6f0b15
import Theorems.hex_bd.hex_e6.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_inl_h
import Theorems.hex_27.hex_cc.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_inr_h
import Theorems.hex_42.hex_53.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_etale_mapping_cylinder_double_section_inl_comp
import Theorems.hex_61.hex_a3.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_etale_mapping_cylinder_double_section_inr_comp
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.EquivalenceOfExcision
variable (R : Type) [CommRing R]
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.EquivalenceOfExcision
theorem _root_.solution (hR : LeafRel) (q : ℕ) (i n : ℤ) (y : Ht q (MM φ) n i)
    (h1 : pull _ (jj φ) (tw q i) n y = 0) (h2 : pull _ (hh φ) (tw q i) n y = 0) : y = 0 := by
  obtain ⟨e, he⟩ := hR q i
  have PO : IsPushout ((chains (ZMod q)).map P'.hom) ((chains (ZMod q)).map (P'.hom ≫ φ.right)) ((chains (ZMod q)).map (ii φ)) ((chains (ZMod q)).map (jj φ)) :=
    (IsPushout.of_hasPushout P'.hom (P'.hom ≫ φ.right)).map _
  let pM : (chains (ZMod q)).obj (MM φ) ⟶ cokernel ((chains (ZMod q)).map P'.hom) := PO.desc (cokernel.π ((chains (ZMod q)).map P'.hom)) 0 (by simp)
  have pM1 : (chains (ZMod q)).map (ii φ) ≫ pM = cokernel.π _ := PO.inl_desc _ _ _
  have pM2 : (chains (ZMod q)).map (jj φ) ≫ pM = 0 := PO.inr_desc _ _ _
  have wκ : (chains (ZMod q)).map P'.hom ≫ (chains (ZMod q)).map (ii φ) ≫ cokernel.π ((chains (ZMod q)).map (jj φ)) = 0 := by
    have hc : P'.hom ≫ ii φ = (P'.hom ≫ φ.right) ≫ jj φ := pushout.condition
    rw [← Category.assoc, ← (chains (ZMod q)).map_comp, hc, (chains (ZMod q)).map_comp, Category.assoc, cokernel.condition, comp_zero]
  let κ : cokernel ((chains (ZMod q)).map P'.hom) ⟶ cokernel ((chains (ZMod q)).map (Jr φ).hom) := cokernel.desc _ _ wκ
  let κ' : cokernel ((chains (ZMod q)).map (Jr φ).hom) ⟶ cokernel ((chains (ZMod q)).map P'.hom) := cokernel.desc ((chains (ZMod q)).map (jj φ)) pM pM2
  have hπ : pM ≫ κ = cokernel.π ((chains (ZMod q)).map (Jr φ).hom) := by
    apply PO.hom_ext
    · rw [← Category.assoc, pM1]; exact cokernel.π_desc _ _ _
    · rw [← Category.assoc, pM2, zero_comp]; exact (cokernel.condition _).symm
  have hκ : κ' ≫ κ = 𝟙 _ := by
    apply coequalizer.hom_ext
    rw [Category.comp_id]; exact (cokernel.π_desc_assoc _ _ _ _).trans hπ
  let s : Hs q (Jr φ) n i := ⟨pull _ (ss φ) _ n y, by
    change pull _ (dbl.inr (Jr φ)) _ n (pull _ (ss φ) _ n y) = 0
    rw [← pull_comp, etale_mapping_cylinder_double_section_inr_comp, pull_comp, h1, map_zero]⟩
  let x := (e (Jr φ) n).symm s
  have hx : (e (Jr φ) n x).1 = HK.pull _ ((chains (ZMod q)).map (ss φ) ≫ cokernel.π _) (tw q i) n x := by
    apply he
    · rw [← Category.assoc, ← (chains (ZMod q)).map_comp, etale_mapping_cylinder_double_section_inl_comp, (chains (ZMod q)).map_id, Category.id_comp]
    · rw [← Category.assoc, ← (chains (ZMod q)).map_comp, etale_mapping_cylinder_double_section_inr_comp, (chains (ZMod q)).map_comp, Category.assoc]
      erw [cokernel.condition, comp_zero]
  have hs : (e (Jr φ) n x).1 = pull _ (ss φ) _ n y := by simp [x, s]
  have hy : y = pull _ (dbl.inl (Jr φ)) _ n (pull _ (ss φ) _ n y) := by
    rw [← pull_comp, etale_mapping_cylinder_double_section_inl_comp, pull_id]
  have hp : (e P' n (HK.pull _ κ (tw q i) n x)).1 = HK.pull _ ((chains (ZMod q)).map (hh φ) ≫ pM) (tw q i) n (HK.pull _ κ (tw q i) n x) := by
    apply he
    · rw [← Category.assoc, ← (chains (ZMod q)).map_comp, inl_h, pM1]
    · rw [← Category.assoc, ← (chains (ZMod q)).map_comp, inr_h, (chains (ZMod q)).map_comp, Category.assoc, pM2, comp_zero]
  have hh0 : pull _ (hh φ) _ n y = HK.pull _ ((chains (ZMod q)).map (hh φ) ≫ pM) (tw q i) n (HK.pull _ κ (tw q i) n x) := by
    rw [← hkc', Category.assoc, hπ, hy, ← pull_comp, ← hs, hx]
    change HK.pull _ ((chains (ZMod q)).map _) _ n _ = _
    have hhs : hh φ ≫ dbl.inl (Jr φ) ≫ ss φ = hh φ := by rw [etale_mapping_cylinder_double_section_inl_comp]; exact Category.comp_id _
    rw [← hkc', ← Category.assoc, ← (chains (ZMod q)).map_comp, Category.assoc, hhs]
  have hz : HK.pull _ κ (tw q i) n x = 0 := by
    apply (e P' n).injective
    rw [map_zero]; apply Subtype.ext; rw [hp, ← hh0, h2]; rfl
  have hx0 : x = 0 := by
    rw [← hki _ (tw q i) n x, ← hκ, hkc', hz, map_zero]
  rw [hy, ← hs, hx0, map_zero]; rfl
end LateralTheory.CohomologicalPurity.EquivalenceOfExcision
