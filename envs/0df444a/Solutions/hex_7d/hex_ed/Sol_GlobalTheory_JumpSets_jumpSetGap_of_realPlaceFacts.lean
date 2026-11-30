-- Prove2me | solution 1 for GlobalTheory.JumpSets.jumpSetGap_of_realPlaceFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:58:45.961525+00:00
-- url     : https://prove2.me/submissions/47a12c65-e1e5-418a-b186-5e89e1031060

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_44.hex_4d.Thm_GlobalTheory_JumpSets_realPlace_t_add_one_lt_size
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.JumpSets
theorem _root_.solution {L : SizeData₂ D} (h : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ ρ, JFacts L j ρ) : ThickPlaceCloudSizes L := by
  intro j hj1 hjm ρ
  have F := h j hj1 hjm ρ
  have hst := realPlace_t_add_one_lt_size F
  have ht0 : (0:ℚ) ≤ D.R.t := Nat.cast_nonneg _
  have htr : (1:ℝ) ≤ D.R.t := by exact_mod_cast F.t_pos
  have hsle := F.s_le
  have he := F.eta_pos
  refine ⟨fun hth up u hu => ?_, fun up u hu => ?_⟩
  · have hsb := F.s_thick hth
    cases up
    · simp only [cloudT, Bool.false_eq_true, ↓reduceIte, dualS, reflS, Set.mem_ofPred_eq] at hu
      obtain ⟨a, ha⟩ := hu
      have h1 := F.v_nonneg a
      have h2 := F.v_le a
      have h1r : (0:ℝ) ≤ (((D.hc ρ).v a : ℚ) : ℝ) := by exact_mod_cast h1
      have e : u = sz D j ρ + (D.hc ρ).v a - ((D.R.t : ℚ) + 1) / 2 := by
        simp only [AdmissibleParameterJ.refl, c0] at ha; linarith
      have hu' : |u| = sz D j ρ + (D.hc ρ).v a - ((D.R.t : ℚ) + 1) / 2 := by
        rw [abs_of_nonneg (by rw [e]; linarith)]; exact e
      rw [hu']; push_cast
      constructor <;> linarith
    · simp only [cloudT, ↓reduceIte, dualS, Set.mem_ofPred_eq] at hu
      obtain ⟨a, ha⟩ := hu
      have h1 := F.v_nonneg a
      have h2 := F.v_le a
      have h1r : (0:ℝ) ≤ (((D.hc ρ).v a : ℚ) : ℝ) := by exact_mod_cast h1
      have e : u = -(sz D j ρ + (D.hc ρ).v a + ((D.R.t : ℚ) + 1) / 2) := by
        simp only [c0] at ha; linarith
      have hu' : |u| = sz D j ρ + (D.hc ρ).v a + ((D.R.t : ℚ) + 1) / 2 := by
        rw [e, abs_neg, abs_of_nonneg (by linarith)]
      rw [hu']; push_cast
      constructor <;> linarith
  · simp only [dualS, Set.mem_ofPred_eq, Set.mem_union] at hu
    have hblock : ∀ x : ℚ, -x - 1 ∈ blockJ D → ((|x| : ℚ) : ℝ) ≤ L.etaSz + D.R.t + 2 := by
      intro x hx
      obtain ⟨c, hc, hce⟩ := hx
      have h1 : (c : ℚ) + 1 ≤ D.R.t := by exact_mod_cast Nat.succ_le_of_lt hc
      have h2 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
      have hx' : |x| ≤ D.R.t := by
        rw [show x = -((c : ℚ) + 1) by linarith, abs_neg, abs_of_nonneg (by linarith)]; exact h1
      have : ((|x| : ℚ) : ℝ) ≤ ((D.R.t : ℚ) : ℝ) := Rat.cast_le.mpr hx'
      rw [Rat.cast_natCast] at this
      linarith
    cases up
    · simp only [lowT, Bool.false_eq_true, ↓reduceIte, reflS, Set.mem_ofPred_eq] at hu
      rcases hu with hu | hu
      · obtain ⟨a, ha⟩ := hu
        have hl := F.low_le a
        push_cast at hl
        rw [abs_le] at hl
        have e : u = (sz D j ρ - (D.hc ρ).b a) - ((D.R.t : ℚ) + 1) / 2 := by
          simp only [AdmissibleParameterJ.refl, c0] at ha; linarith
        rw [Rat.cast_abs, e, abs_le]; push_cast
        constructor <;> linarith [hl.1, hl.2]
      · exact hblock u hu
    · simp only [lowT, ↓reduceIte] at hu
      rcases hu with hu | hu
      · obtain ⟨a, ha⟩ := hu
        have hl := F.low_le a
        push_cast at hl
        rw [abs_le] at hl
        have e : u = -(sz D j ρ - (D.hc ρ).b a) - ((D.R.t : ℚ) + 1) / 2 := by
          simp only [c0] at ha; linarith
        rw [Rat.cast_abs, e, abs_le]; push_cast
        constructor <;> linarith [hl.1, hl.2]
      · exact hblock u hu
end GlobalTheory.JumpSets
