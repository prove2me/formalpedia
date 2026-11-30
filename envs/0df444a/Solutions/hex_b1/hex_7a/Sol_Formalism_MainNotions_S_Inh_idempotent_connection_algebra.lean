-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.idempotent_connection_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:43:49.333813+00:00
-- url     : https://prove2.me/submissions/54bcadf4-1418-4f33-8912-b9b5d1ca126b

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {A : Type*} [Ring A] (P D a h : A) (hP : P * P = P) (hD : D = D * P + P * D)
    (hh : h = P * a * P + P * D * (1 - P) - (1 - P) * D * P) :
    D + h * P = P * h ∧ (1 - P) * h * (1 - P) = 0 ∧ P * h * P = P * a * P := by
  have hPDP : P * D * P = 0 := by
    have e : P * D * P = P * D * P + P * D * P := by
      calc P * D * P = P * (D * P + P * D) * P := by rw [← hD]
        _ = P * D * (P * P) + (P * P) * D * P := by noncomm_ring
        _ = P * D * P + P * D * P := by rw [hP]
    exact left_eq_add.mp e
  have e0 : h = P * a * P + P * D - D * P := by
    calc h = P * a * P + P * D - P * D * P - D * P + P * D * P := by rw [hh]; noncomm_ring
      _ = P * a * P + P * D - D * P := by rw [hPDP]; simp
  have e1 : h * P = P * a * P - D * P := by
    calc h * P = P * a * (P * P) + P * D * P - D * (P * P) := by rw [e0]; noncomm_ring
      _ = P * a * P - D * P := by rw [hP, hPDP]; simp
  have e2 : P * h = P * a * P + P * D := by
    calc P * h = (P * P) * a * P + (P * P) * D - P * D * P := by rw [e0]; noncomm_ring
      _ = P * a * P + P * D := by rw [hP, hPDP]; simp
  have hD2 : D - D * P = P * D := by
    rw [sub_eq_iff_eq_add, add_comm]; exact hD
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]
    calc D + (P * a * P - D * P) = P * a * P + (D - D * P) := by abel
      _ = P * a * P + P * D := by rw [hD2]
  · calc (1 - P) * h * (1 - P) = h - h * P - P * h + P * (h * P) := by noncomm_ring
      _ = h - (P * a * P - D * P) - (P * a * P + P * D) + P * (P * a * P - D * P) := by rw [e1, e2]
      _ = (P * a * P + P * D - D * P) - (P * a * P - D * P) - (P * a * P + P * D) + P * (P * a * P - D * P) := by
          rw [← e0]
      _ = -(P * a * P) + (P * P) * a * P - P * D * P := by noncomm_ring
      _ = 0 := by rw [hP, hPDP]; simp
  · calc P * h * P = P * (h * P) := by noncomm_ring
      _ = (P * P) * a * P - P * D * P := by rw [e1]; noncomm_ring
      _ = P * a * P := by rw [hP, hPDP]; simp
end Formalism.MainNotions.S.Inh
