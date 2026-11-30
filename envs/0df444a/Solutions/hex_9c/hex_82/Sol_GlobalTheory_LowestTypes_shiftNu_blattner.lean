-- Prove2me | solution 1 for GlobalTheory.LowestTypes.shiftNu_blattner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:13.867707+00:00
-- url     : https://prove2.me/submissions/89c3b6bb-321d-469f-9c6b-4e6b48fff114

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_0d.hex_b5.Thm_GlobalTheory_LowestTypes_below_add_above
import Theorems.hex_d4.hex_24.Thm_GlobalTheory_LowestTypes_sum_getD
import Theorems.hex_32.hex_85.Thm_GlobalTheory_LowestTypes_getD_mem
import Theorems.hex_c3.hex_12.Thm_P2M_GlobalTheory_LowestTypes_getD_map__7688c4c40317
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes
namespace GlobalTheory.LowestTypes
theorem _root_.solution {p q : ℕ} {l₁ l₂ : List ℚ} (h₁ : l₁.length = p) (h₂ : l₂.length = q)
    (nd : (l₁ ++ l₂).Nodup) (c : ℚ) :
    shiftNu c (blattner (ofBlocks l₁ l₂ : Ix p q → ℚ)) =
      ofBlocks (l₁.map fun v => v + below l₂ v - below l₁ v - 1 / 2 + ((p : ℚ) - q) / 2 - c)
        (l₂.map fun v => v + below l₁ v - below l₂ v - 1 / 2 + ((q : ℚ) - p) / 2 + c) := by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 nd
  have e1 := fun v => sum_getD h₁ fun e => if e < v then (1 : ℚ) else 0
  have e2 := fun v => sum_getD h₂ fun e => if e < v then (1 : ℚ) else 0
  have e3 := fun v => sum_getD h₁ fun e => if v < e then (1 : ℚ) else 0
  have e4 := fun v => sum_getD h₂ fun e => if v < e then (1 : ℚ) else 0
  funext a
  rcases a with i | i
  · have hm := getD_mem h₁ i
    have a1 := below_add_above l₁ (l₁.getD i 0)
    have a2 := below_add_above l₂ (l₁.getD i 0)
    rw [List.count_eq_one_of_mem n1 hm, h₁] at a1
    rw [List.count_eq_zero_of_not_mem (fun h => n3 _ hm _ h rfl), h₂] at a2
    simp only [shiftNu, blattner, rhoNC, Finset.card_filter, Fintype.sum_sum_type]
    simp only [sameBlock, ofBlocks, getD_map' h₁, not_true, not_false_iff, true_and, false_and, if_false]
    push_cast
    rw [e1, e2, e3, e4]
    simp only [below, above] at a1 a2 ⊢
    simp only [Finset.sum_const_zero]
    push_cast at a1 a2
    linarith
  · have hm := getD_mem h₂ i
    have a1 := below_add_above l₁ (l₂.getD i 0)
    have a2 := below_add_above l₂ (l₂.getD i 0)
    rw [List.count_eq_one_of_mem n2 hm, h₂] at a2
    rw [List.count_eq_zero_of_not_mem (fun h => n3 _ h _ hm rfl), h₁] at a1
    simp only [shiftNu, blattner, rhoNC, Finset.card_filter, Fintype.sum_sum_type]
    simp only [sameBlock, ofBlocks, getD_map' h₂, not_true, not_false_iff, true_and, false_and, if_false]
    push_cast
    rw [e1, e2, e3, e4]
    simp only [below, above] at a1 a2 ⊢
    simp only [Finset.sum_const_zero]
    push_cast at a1 a2
    linarith
end GlobalTheory.LowestTypes
