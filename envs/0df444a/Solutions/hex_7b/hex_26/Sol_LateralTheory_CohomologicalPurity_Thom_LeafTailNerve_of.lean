-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafTailNerve_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:05:23.566957+00:00
-- url     : https://prove2.me/submissions/3958ee96-76e6-46bf-a575-51f531bf7e42

import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
import Definitions.hex_4c.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailNervePf
import Theorems.hex_10.hex_40.Thm_LateralTheory_CohomologicalPurity_Thom_evalProdIso_hom_naturality
import Theorems.hex_b8.hex_52.Thm_LateralTheory_CohomologicalPurity_Thom_evalProdIso_inv_naturality
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext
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


attribute [reassoc] LateralTheory.CohomologicalPurity.Thom.evalProdIso_hom_naturality

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution (hN : LeafNerveSplit) (hU : LeafUnitsRep) : LeafTailNerve := by
  intro d R _ n
  obtain ⟨R', _, ψ, ⟨r⟩⟩ := hU R n.unop.len
  obtain ⟨a₁, a₀, w⟩ := hN d n
  let r' : Uts n.unop.len ⨯ (sp R).obj n ≅ (sp R').obj (op (SimplexCategory.mk 0)) := r
  let f₁ : (PR (d + 1) 1 R).obj n ≅ (PR (d + 1) 1 R').obj (op (SimplexCategory.mk 0)) :=
    evP n _ _ ≪≫ prod.mapIso a₁ (Iso.refl _) ≪≫ prod.associator _ _ _ ≪≫ prod.mapIso (Iso.refl _) r' ≪≫
      (evP (op (SimplexCategory.mk 0)) (Pj (d + 1) 1) (sp R')).symm
  let f₀ : (PR d 0 R).obj n ≅ (PR d 0 R').obj (op (SimplexCategory.mk 0)) :=
    evP n _ _ ≪≫ prod.mapIso a₀ (Iso.refl _) ≪≫ prod.associator _ _ _ ≪≫ prod.mapIso (Iso.refl _) r' ≪≫
      (evP (op (SimplexCategory.mk 0)) (Pj d 0) (sp R')).symm
  have w1 : (Pj.tail d).app n ≫ a₀.hom ≫ prod.fst = a₁.hom ≫ prod.fst ≫ (Pj.tail d).app (op (SimplexCategory.mk 0)) := by
    rw [reassoc_of% w]; simp
  have w2 : (Pj.tail d).app n ≫ a₀.hom ≫ prod.snd = a₁.hom ≫ prod.snd := by
    rw [reassoc_of% w]; simp
  refine ⟨R', inferInstance, ψ, f₁, f₀, ?_⟩
  simp only [f₁, f₀, Iso.trans_hom, Iso.symm_hom, prod.mapIso_hom, Iso.refl_hom, Category.assoc]
  erw [evalProdIso_inv_naturality, evalProdIso_hom_naturality_assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  apply prod.hom_ext
  · simp; rw [w1, w2]
  · simp; rw [w1, w2]
end LateralTheory.CohomologicalPurity.Thom
