-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafEqvOfExc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:40.270136+00:00
-- url     : https://prove2.me/submissions/9f4c0c36-d65c-4dfe-9af0-c273628aac86

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
import Theorems.hex_54.hex_e1.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_jr
import Theorems.hex_a5.hex_33.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_j_gM
import Theorems.hex_50.hex_08.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_gM_fold
import Theorems.hex_12.hex_1c.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_h_gM
import Theorems.hex_27.hex_cc.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_inr_h
import Theorems.hex_98.hex_ba.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_key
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.EquivalenceOfExcision
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hR : LeafRel) : LeafEqvOfExc := by
  intro q P' P φ hE i n
  open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut in
  constructor
  · intro a b hab
    rw [← sub_eq_zero] at hab ⊢
    rw [← map_sub] at hab
    set x := a - b
    have h1 : pull _ (dbl.inr P) (tw q i) n x = 0 := by
      rw [← j_gM φ, pull_comp, hab, map_zero]
    have h2 : Hs.pull q φ n i ⟨x, h1⟩ = 0 := by
      apply Subtype.ext
      change pull _ (dbl.map φ) _ n x = 0
      rw [← h_gM φ, pull_comp, hab, map_zero]
    have := (hE n i).1 (h2.trans (map_zero _).symm)
    exact congrArg Subtype.val this
  · intro y
    set y0 := y - pull _ (rr φ) (tw q i) n (pull _ (jj φ) (tw q i) n y)
    have hy0 : pull _ (jj φ) (tw q i) n y0 = 0 := by
      simp only [y0, map_sub]; rw [← pull_comp, jr, pull_id, sub_self]
    let z : Hs q P' n i := ⟨pull _ (hh φ) _ n y0, by
      change pull _ (dbl.inr P') _ n (pull _ (hh φ) _ n y0) = 0
      rw [← pull_comp, inr_h, pull_comp, hy0, map_zero]⟩
    obtain ⟨x, hx⟩ := (hE n i).2 z
    have hd : pull _ (gM φ) (tw q i) n x.1 - y0 = 0 := by
      apply key φ hR q i n
      · rw [map_sub, ← pull_comp, j_gM, hy0, sub_zero]; exact x.2
      · rw [map_sub, ← pull_comp, h_gM, sub_eq_zero]; exact congrArg Subtype.val hx
    refine ⟨x.1 + pull _ (dbl.fold P) (tw q i) n (pull _ (jj φ) (tw q i) n y), ?_⟩
    rw [map_add, ← pull_comp, gM_fold, sub_eq_zero.mp hd]
    simp [y0]
end LateralTheory.CohomologicalPurity.TubeCut
