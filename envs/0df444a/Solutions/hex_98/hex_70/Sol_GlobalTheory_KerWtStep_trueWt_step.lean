-- Prove2me | solution 1 for GlobalTheory.KerWtStep.trueWt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:30:29.183495+00:00
-- url     : https://prove2.me/submissions/685df9de-b4e9-49fb-be8c-6f93c9e50f45

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetLL
import Definitions.hex_38.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueWeightConsecutiveStepsPartition
import Theorems.hex_40.hex_22.Thm_GlobalTheory_KerWtStep_lamTG_w
import Theorems.hex_92.hex_67.Thm_GlobalTheory_KerWtStep_detShift_eq
import Theorems.hex_6f.hex_1f.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_last_pos
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_48.hex_b4.Thm_Formalism_MainNotions_GL3Columns_wtRec_thm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.KerJ NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.KerWtStep
open Formalism.MainNotions.GL3Columns
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {Pm : PeriodMap D.R C}
namespace GlobalTheory.KerWtStep
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (C : ColumnChain D.R D.what₂.Tau (D.hcW u)) (A : ColumnsAtT D.R C) (Pm : PeriodMap D.R C)
    (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A Pm) (i : ℕ), i < D.R.m →
    ∃ n : D.what₂.Tau → ℕ, (∀ τ r, (lamTG M i τ).natW r + n τ = nuT D u i τ r) ∧
      (∀ τ, (lamTG M i τ).detShift + C.sSharp i τ = n τ) ∧
      (∀ τ r, (lamTG M (i + 1) τ).natW r = extNu (D.R.N (i + 1)) (fun τ r => (lamTG M i τ).natW r + n τ) τ r) ∧
      ∀ τ, (lamTG M (i + 1) τ).detShift = -C.sDiv i τ := by
  intro D u C A Pm M i hi
  have hN := D.R.N_pos i
  have hlt : D.R.N i < D.R.N (i + 1) := by unfold Ranks.N; rw [Nat.succ_mul]; omega
  have hS : ∀ τ, (C.sSharp i τ : ℚ) = sJ' D u τ i := fun τ => ((wtRec_thm D u τ i hi).1 C).1
  have hD : ∀ τ, (C.sDiv i τ : ℚ) = sJ D u τ i := fun τ => ((wtRec_thm D u τ i hi).1 C).2
  have hnu : ∀ τ r, r < D.R.N i → DV.nuRow D u (i + 1) τ r = ((nuTr D u τ i r : ℚ) : ℝ) :=
    fun τ => (wtRec_thm D u τ i hi).2
  have wi := fun τ (r : Fin (D.R.N i)) => lamTG_w M i hi.le τ r
  have wi1 := fun τ (r : Fin (D.R.N (i + 1))) => lamTG_w M (i + 1) hi τ r
  have ds0 := fun τ => detShift_eq (lamTG M i τ) hN
  have ds1 := fun τ => detShift_eq (lamTG M (i + 1) τ) (D.R.N_pos (i + 1))
  have anti0 : ∀ τ (r : Fin (D.R.N i)), (lamTG M i τ).w ⟨D.R.N i - 1, by omega⟩ ≤ (lamTG M i τ).w r :=
    fun τ r => (lamTG M i τ).anti (show r ≤ ⟨D.R.N i - 1, by omega⟩ from Fin.le_def.2 (by simp; omega))
  have dq1 : ∀ τ, (((lamTG M (i + 1) τ).detShift : ℤ) : ℚ) = -sJ D u τ i := by
    intro τ
    rw [ds1, wi1]
    simp only [lamTr, if_neg (show ¬ (D.R.N (i + 1) - 1 < D.R.N i) by omega),
      if_pos (show D.R.N (i + 1) - 1 < D.R.N (i + 1) by omega)]
  have hpos : ∀ τ, 0 < (lamTG M i τ).detShift + C.sSharp i τ := by
    intro τ
    have h := RowWeightLemmas.nuRow_last_pos D u i hi τ
    rw [hnu τ _ (by omega)] at h
    have e : (((lamTG M i τ).detShift + C.sSharp i τ : ℤ) : ℚ) = nuTr D u τ i (D.R.N i - 1) := by
      rw [ds0]; push_cast; rw [wi, hS]; rfl
    have h' : (0 : ℚ) < nuTr D u τ i (D.R.N i - 1) := by exact_mod_cast h
    rw [← e] at h'
    exact_mod_cast h'
  refine ⟨fun τ => ((lamTG M i τ).detShift + C.sSharp i τ).toNat, ?_, ?_, ?_, ?_⟩
  · intro τ r
    have key : DV.nuRow D u (i + 1) τ r = ((((lamTG M i τ).w r + C.sSharp i τ : ℤ)) : ℝ) := by
      rw [hnu τ r r.2]
      have e : ((((lamTG M i τ).w r + C.sSharp i τ : ℤ)) : ℚ) = nuTr D u τ i r := by
        push_cast; rw [wi, hS]; rfl
      rw [← e, Rat.cast_intCast]
    unfold nuT
    rw [key, ← Int.floor_toNat, Int.floor_intCast]
    have a := anti0 τ r
    have d := ds0 τ
    have p := hpos τ
    unfold DomWeight.natW
    dsimp only
    omega
  · intro τ
    exact (Int.toNat_of_nonneg (hpos τ).le).symm
  · intro τ r
    unfold DomWeight.natW extNu
    by_cases h : r.1 < D.R.N i
    · rw [dif_pos h]
      have e : (lamTG M (i + 1) τ).w r - (lamTG M (i + 1) τ).detShift = (lamTG M i τ).w ⟨r.1, h⟩ + C.sSharp i τ := by
        have : (((lamTG M (i + 1) τ).w r - (lamTG M (i + 1) τ).detShift : ℤ) : ℚ) =
            (((lamTG M i τ).w ⟨r.1, h⟩ + C.sSharp i τ : ℤ) : ℚ) := by
          push_cast
          rw [wi1, dq1, wi, hS]
          simp only [lamTr, if_pos h]
          ring
        exact_mod_cast this
      rw [e]
      have a := anti0 τ ⟨r.1, h⟩
      have d := ds0 τ
      have p := hpos τ
      dsimp only
      omega
    · rw [dif_neg h]
      have e : (lamTG M (i + 1) τ).w r - (lamTG M (i + 1) τ).detShift = 0 := by
        have : (((lamTG M (i + 1) τ).w r - (lamTG M (i + 1) τ).detShift : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
          push_cast
          rw [wi1, dq1]
          simp only [lamTr, if_neg h, if_pos r.2]
          ring
        exact_mod_cast this
      rw [e]
      rfl
  · intro τ
    have : (((lamTG M (i + 1) τ).detShift : ℤ) : ℚ) = ((-C.sDiv i τ : ℤ) : ℚ) := by
      push_cast; rw [dq1, hD]
    exact_mod_cast this
end GlobalTheory.KerWtStep
