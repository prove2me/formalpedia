-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:17:51.926249+00:00
-- url     : https://prove2.me/submissions/30e5ac2c-df47-43f0-9b1b-13b908fe98be

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_cb.hex_0c.Thm_GlobalTheory_Hk3_Smith_blk_zero_zero
import Theorems.hex_93.hex_db.Thm_GlobalTheory_Hk3_Smith_blk_zero_succ
import Theorems.hex_ee.hex_ba.Thm_GlobalTheory_Hk3_Smith_blk_succ_zero
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_Hk3_Smith_blk_succ_succ
import Theorems.hex_9c.hex_01.Thm_GlobalTheory_Hk3_Smith_nilp_unimod
import Theorems.hex_ce.hex_b9.Thm_GlobalTheory_Hk3_Smith_div_int
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


attribute [local simp] GlobalTheory.Hk3.Smith.blk_zero_zero
attribute [local simp] GlobalTheory.Hk3.Smith.blk_zero_succ
attribute [local simp] GlobalTheory.Hk3.Smith.blk_succ_zero
attribute [local simp] GlobalTheory.Hk3.Smith.blk_succ_succ

set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.Smith
theorem _root_.solution {m n : ℕ} (x : Matrix (Fin (m+1)) (Fin (n+1)) L) (hp : x 0 0 ≠ 0)
    (hmax : ∀ i j, Valued.v (x i j) ≤ Valued.v (x 0 0)) :
    ∃ (R : Matrix (Fin (m+1)) (Fin (m+1)) L) (C : Matrix (Fin (n+1)) (Fin (n+1)) L), IsUnimod R ∧ IsUnimod C ∧
      R * x * C = blk (x 0 0) (Matrix.of fun i j => (R * x * C) i.succ j.succ) := by
  set p := x 0 0 with hpdef
  let A : Matrix (Fin (m+1)) (Fin (m+1)) L := Matrix.of fun i j => if i ≠ 0 ∧ j = 0 then x i 0 / p else 0
  let B : Matrix (Fin (n+1)) (Fin (n+1)) L := Matrix.of fun i j => if i = 0 ∧ j ≠ 0 then x 0 j / p else 0
  have hAi : ∀ i j, A i j ∈ Formalism.UG.intL L := by
    intro i j; simp only [A, Matrix.of_apply]; split_ifs
    · exact div_int hp (hmax _ _)
    · exact Subring.zero_mem _
  have hBi : ∀ i j, B i j ∈ Formalism.UG.intL L := by
    intro i j; simp only [B, Matrix.of_apply]; split_ifs
    · exact div_int hp (hmax _ _)
    · exact Subring.zero_mem _
  have hAA : A * A = 0 := by
    ext i j; simp only [Matrix.mul_apply, A, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _; by_cases hk : k = 0 <;> simp [hk]
  have hBB : B * B = 0 := by
    ext i j; simp only [Matrix.mul_apply, B, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _; by_cases hk : k = 0 <;> simp [hk]
  have hy : ∀ i j, ((1 - A) * x : Matrix (Fin (m+1)) (Fin (n+1)) L) i j = x i j - (if i ≠ 0 then x i 0 / p * x 0 j else 0) := by
    intro i j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single 0]
    · by_cases hi : i = 0 <;> simp [A, hi]
    · intro k _ hk; simp [A, hk]
    · simp
  set y : Matrix (Fin (m+1)) (Fin (n+1)) L := (1 - A) * x with hydef
  have hz : ∀ i j, (y * (1 - B) : Matrix (Fin (m+1)) (Fin (n+1)) L) i j =
      y i j - (if j ≠ 0 then y i 0 * (x 0 j / p) else 0) := by
    intro i j
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single 0]
    · by_cases hj : j = 0 <;> simp [B, hj]
    · intro k _ hk; simp [B, hk]
    · simp
  refine ⟨1 - A, 1 - B, nilp_unimod A hAi hAA, nilp_unimod B hBi hBB, ?_⟩
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [hz, hy]; simp [p]
  · rw [hz, hy, hy]; simp [Fin.succ_ne_zero, p]; rw [mul_div_cancel₀ _ (show x 0 0 ≠ 0 from hp), sub_self]
  · rw [hz, hy]; simp [Fin.succ_ne_zero, p]; rw [div_mul_cancel₀ _ (show x 0 0 ≠ 0 from hp), sub_self]
  · simp
end GlobalTheory.Hk3.Smith
