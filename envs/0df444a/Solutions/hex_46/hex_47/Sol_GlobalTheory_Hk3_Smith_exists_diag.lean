-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.exists_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:28:07.956777+00:00
-- url     : https://prove2.me/submissions/3264c95e-f737-4950-8624-9e83cdfa2eed

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_61.hex_04.Thm_GlobalTheory_Hk3_Smith_isUnimod_one
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_Hk3_Smith_IsUnimod_mul
import Theorems.hex_50.hex_15.Thm_GlobalTheory_Hk3_Smith_perm_mul_left
import Theorems.hex_c9.hex_6e.Thm_GlobalTheory_Hk3_Smith_perm_mul_right
import Theorems.hex_e2.hex_ad.Thm_GlobalTheory_Hk3_Smith_isUnimod_permL
import Theorems.hex_50.hex_1e.Thm_GlobalTheory_Hk3_Smith_isUnimod_permR
import Theorems.hex_cb.hex_0c.Thm_GlobalTheory_Hk3_Smith_blk_zero_zero
import Theorems.hex_93.hex_db.Thm_GlobalTheory_Hk3_Smith_blk_zero_succ
import Theorems.hex_ee.hex_ba.Thm_GlobalTheory_Hk3_Smith_blk_succ_zero
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_Hk3_Smith_blk_succ_succ
import Theorems.hex_d4.hex_09.Thm_GlobalTheory_Hk3_Smith_blk_mul
import Theorems.hex_03.hex_47.Thm_GlobalTheory_Hk3_Smith_isUnimod_blk
import Theorems.hex_77.hex_8e.Thm_GlobalTheory_Hk3_Smith_clear
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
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
theorem _root_.solution : ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) L),
    ∃ (P : Matrix (Fin m) (Fin m) L) (Q : Matrix (Fin n) (Fin n) L),
      IsUnimod P ∧ IsUnimod Q ∧ IsDiagF (P * x * Q) := by
  intro m
  induction m with
  | zero => intro n x; exact ⟨1, 1, isUnimod_one, isUnimod_one, fun i => i.elim0⟩
  | succ m ih =>
    intro n x
    cases n with
    | zero => exact ⟨1, 1, isUnimod_one, isUnimod_one, fun _ j => j.elim0⟩
    | succ n =>
      by_cases hx : ∀ i j, x i j = 0
      · refine ⟨1, 1, isUnimod_one, isUnimod_one, fun i j _ => ?_⟩
        simp [hx i j]
      push_neg at hx
      obtain ⟨i0, j0, hx0⟩ := hx
      obtain ⟨⟨r, c⟩, -, hrc⟩ := Finset.exists_max_image Finset.univ
        (fun q : Fin (m+1) × Fin (n+1) => Valued.v (x q.1 q.2)) ⟨(i0, j0), Finset.mem_univ _⟩
      set x1 : Matrix (Fin (m+1)) (Fin (n+1)) L := x.submatrix (Equiv.swap 0 r) (Equiv.swap 0 c) with hx1
      have h00 : x1 0 0 = x r c := by simp [x1, Equiv.swap_apply_left]
      have hp : x1 0 0 ≠ 0 := by
        rw [h00]; intro h
        have h2 : Valued.v (x i0 j0) ≤ Valued.v (x r c) := hrc (i0, j0) (Finset.mem_univ _)
        rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h2
        exact hx0 h2
      have hmax : ∀ i j, Valued.v (x1 i j) ≤ Valued.v (x1 0 0) := by
        intro i j; rw [h00]
        exact hrc (Equiv.swap 0 r i, Equiv.swap 0 c j) (Finset.mem_univ _)
      obtain ⟨R, C, hR, hC, hz⟩ := clear x1 hp hmax
      set w : Matrix (Fin m) (Fin n) L := Matrix.of fun (i : Fin m) (j : Fin n) => (R * x1 * C) i.succ j.succ with hw
      obtain ⟨P0, Q0, hP0, hQ0, hD⟩ := ih n w
      refine ⟨blk 1 P0 * R * (1 : Matrix (Fin (m+1)) (Fin (m+1)) L).submatrix (Equiv.swap 0 r) id,
        (1 : Matrix (Fin (n+1)) (Fin (n+1)) L).submatrix id (Equiv.swap 0 c) * C * blk 1 Q0,
        ((isUnimod_blk hP0).mul hR).mul (isUnimod_permL _),
        ((isUnimod_permR _).mul hC).mul (isUnimod_blk hQ0), ?_⟩
      have hsw : (1 : Matrix (Fin (m+1)) (Fin (m+1)) L).submatrix (Equiv.swap 0 r) id * x *
          (1 : Matrix (Fin (n+1)) (Fin (n+1)) L).submatrix id (Equiv.swap 0 c) = x1 := by
        rw [perm_mul_left, perm_mul_right]; rfl
      have heq : blk 1 P0 * R * (1 : Matrix (Fin (m+1)) (Fin (m+1)) L).submatrix (Equiv.swap 0 r) id * x *
          ((1 : Matrix (Fin (n+1)) (Fin (n+1)) L).submatrix id (Equiv.swap 0 c) * C * blk 1 Q0) =
          blk (x1 0 0) (P0 * w * Q0) := by
        calc _ = blk 1 P0 * (R * ((1 : Matrix (Fin (m+1)) (Fin (m+1)) L).submatrix (Equiv.swap 0 r) id * x *
              (1 : Matrix (Fin (n+1)) (Fin (n+1)) L).submatrix id (Equiv.swap 0 c)) * C) * blk 1 Q0 := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hsw, hz, blk_mul, blk_mul, one_mul, mul_one]
      rw [heq]
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simp
      · simp
      · simp only [blk_succ_succ]
        exact hD i j (by simpa [Fin.val_succ] using hij)
end GlobalTheory.Hk3.Smith
