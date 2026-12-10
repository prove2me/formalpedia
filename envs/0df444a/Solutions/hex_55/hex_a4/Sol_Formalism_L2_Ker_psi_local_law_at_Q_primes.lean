-- Prove2me | solution 1 for Formalism.L2.Ker.psi_local_law_at_Q_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:22.037193+00:00
-- url     : https://prove2.me/submissions/fa0ffe55-a266-4e28-97df-e99a26a226c8

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_b8.hex_9a.Thm_Formalism_L2_Ker_xiZ_inv_mul
import Theorems.hex_b8.hex_a5.Thm_Formalism_L2_Ker_xiZ_mul_one
import Theorems.hex_d2.hex_df.Thm_Formalism_L2_Ker_redMQ_inv_mul
import Theorems.hex_c9.hex_5e.Thm_Formalism_L2_Ker_phiQ_lawG
import Theorems.hex_0c.hex_4e.Thm_Formalism_L2_Ker_jq_scal
import Theorems.hex_9f.hex_ef.Thm_Formalism_L2_Ker_det_first_parabolic_eq_det_block
import Theorems.hex_46.hex_b0.Thm_Formalism_L2_Ker_joinCol_move
import Theorems.hex_78.hex_44.Thm_Formalism_L2_Ker_levQ_lam_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_eb.hex_43.Thm_Formalism_L2_Ker_cOf_topB
import Theorems.hex_78.hex_8c.Thm_Formalism_L2_Ker_qOf_memB
import Theorems.hex_a4.hex_cb.Thm_Formalism_L2_Ker_redMQ_mul_inv
import Theorems.hex_3f.hex_24.Thm_Formalism_L2_Ker_redP_detEquiv
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Ker_unitV_eq
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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



set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
set_option maxHeartbeats 400000
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {G : ChGlob X R.m} {m2 : ℕ} (hOk : L.Ok Ch sel mu cst G m2) (hU : QUnif sel mu)
    (al : L.β m2) (b : L.β (m2 + 1)) : PsiLawQ Ch sel mu cst L m2 al b := by
  intro w hw c₀ c x₀ y'
  have hm := hOk.hm
  have hwQ : w.1 ∈ QE sel (mu : Chr X.F X.E X.K) := (Finset.mem_union.mp w.2).resolve_left hw
  have hq : ((qOf w.1 : ℕ) : 𝓞 X.E) ∈ w.1.asIdeal := qOf_memB w.1
  have hu := hU w.1 hwQ
  have hq0 := ciQ_ne_zero hu
  have hgrp : ∀ (j : ℕ) (bb : L.β j) (c' : ↥(GLint X.E (R.N j) w.1)), c' ∈ (L.levQ j bb ⟨w.1, hwQ⟩).H →
      ∃ rr : AutY X R j, rr ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j w.1) (L.h j bb w) ∧
        ∀ x, rr (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (c'.1 x) := by
    intro j bb c' h1
    rw [hOk.grpQ j bb ⟨w.1, hwQ⟩, Subgroup.mem_subgroupOf] at h1
    exact h1
  have hJ : ∀ (j : ℕ) (bb : L.β j) (rr : AutY X R j), rr ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j w.1) (L.h j bb w) →
      ((L.h j bb w)⁻¹ * rr * L.h j bb w : AutY X R j) ∈ LocE.JQ w.1 (qOf w.1) (R.k + j) (R.N j) (cOf R j) := by
    intro j bb rr hrr
    have h2 : ((L.h j bb w)⁻¹ * rr * L.h j bb w : AutY X R j) ∈ Jat (Pr := Pr) (R := R) cst.sharp j w.1 := by
      simpa [MulAut.conj_apply] using hrr.2
    unfold Jat at h2
    rwa [if_neg hw] at h2
  obtain ⟨rc, hCc, hxc⟩ := hgrp (m2 + 1) b c.1 c.2
  obtain ⟨ri, hCi, hxi⟩ := hgrp m2 al c₀.1⁻¹ (Subgroup.inv_mem _ c₀.2)
  have hc0 : cOf R m2 = 1 := by unfold cOf; omega
  have hc1 : cOf R (m2 + 1) = 0 := cOf_topB hm
  have hmul : m2 * (R.t + 1) = m2 * R.t + m2 := by ring
  have hmul1 : (m2 + 1) * (R.t + 1) = (m2 + 1) * R.t + (m2 + 1) := by ring
  have a1 : R.k ≤ R.N m2 := by unfold Ranks.N; omega
  have a2 : R.k ≤ R.N (m2 + 1) := by unfold Ranks.N; omega
  have a3 : R.k + m2 ≤ R.N m2 := by unfold Ranks.N; omega
  have a4 : R.k + (m2 + 1) ≤ R.N (m2 + 1) := by unfold Ranks.N; omega
  have e' : R.k + m2 + cOf R m2 = R.r := by unfold Ranks.r; omega
  have e : R.k + (m2 + 1) + cOf R (m2 + 1) = R.r := by unfold Ranks.r; omega
  have hr' : R.r ≤ R.N m2 + cOf R m2 := by omega
  have hr : R.r ≤ R.N (m2 + 1) + cOf R (m2 + 1) := by omega
  have hone : ((L.h (m2 + 1) b w)⁻¹ * rc * L.h (m2 + 1) b w : AutY X R (m2 + 1)) = rc := by
    rw [hOk.last_h]
    simp
  have hJc : rc ∈ LocE.JQ w.1 (qOf w.1) (R.k + (m2 + 1)) (R.N (m2 + 1)) (cOf R (m2 + 1)) := by
    have := hJ (m2 + 1) b rc hCc
    rwa [hone] at this
  have hJi := hJ m2 al ri hCi
  have hlb := levQ_lam_eq Ch sel mu cst L hOk (m2 + 1) (by rw [hc1]) b w hw c rc hCc hxc
  rw [hone] at hlb
  have hla := levQ_lam_eq Ch sel mu cst L hOk m2 (by rw [hc0]) al w hw c₀⁻¹ ri hCi hxi
  rw [map_inv] at hla
  obtain ⟨Sc, hSc⟩ : ∃ Sc : X.K, ∀ (x₁ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y₁ : Sp X.E (R.N (m2 + 1))),
      PsiAt Ch sel mu cst m2 w (L.h m2 al w) x₁ y₁ = Sc * LocE.PhiQ (qOf w.1) (resChar (mu : Chr X.F X.E X.K) w.1) R.k R.r (cOf R m2) (R.N m2)
        (cOf R (m2 + 1)) (R.N (m2 + 1)) (joinCol x₁ y₁ ∘ₗ (L.h m2 al w).toLinearMap) := by
    refine ⟨Loc.om (muAt Ch sel mu cst m2 w) (LocE.vP w.1 (qOf w.1)) (cst.sq w) (L.h m2 al w) (1 : AutY X R (m2 + 1)) (fun _ => 1) 0, fun x₁ y₁ => ?_⟩
    unfold PsiAt omPhi Loc.om PhiAt
    rw [if_neg hw, mul_one]
    rfl
  have hj := joinCol_move hc0 hCi.1.1 hxi hxc x₀ y'
  have e3 : (rc.toLinearMap ∘ₗ joinCol x₀ y' ∘ₗ ri.toLinearMap) ∘ₗ (L.h m2 al w).toLinearMap =
      rc.toLinearMap ∘ₗ (joinCol x₀ y' ∘ₗ (L.h m2 al w).toLinearMap) ∘ₗ
        (((L.h m2 al w)⁻¹ * ri * L.h m2 al w : AutY X R m2)).toLinearMap := by
    refine LinearMap.ext fun v => ?_
    show rc (joinCol x₀ y' (ri (L.h m2 al w v))) = rc (joinCol x₀ y' (L.h m2 al w ((L.h m2 al w).symm (ri (L.h m2 al w v)))))
    rw [LinearEquiv.apply_symm_apply]
  have d1 : (redMQ w.1 (((L.h m2 al w)⁻¹ * ri * L.h m2 al w : AutY X R m2)).toLinearMap).det = (redMQ w.1 (c₀.1⁻¹).1.toLinearMap).det := by
    rw [← redP_detEquiv w.1 hJi.1, ← redP_detEquiv w.1 (c₀.1⁻¹).2, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left, det_first_parabolic_eq_det_block hCi.1.1 hxi]
  have d2 : (redMQ w.1 rc.toLinearMap).det = (redMQ w.1 c.1.1.toLinearMap).det := by
    rw [← redP_detEquiv w.1 hJc.1, ← redP_detEquiv w.1 c.1.2, det_first_parabolic_eq_det_block hCc.1.1 hxc]
  have hs1 : rhoS Ch sel mu m2 w (LinearEquiv.det (c₀.1⁻¹).1 : X.Eˣ) *
      xiZ (resChar (mu : Chr X.F X.E X.K) w.1) (redMQ w.1 (c₀.1⁻¹).1.toLinearMap).det = 1 := by
    unfold rhoS
    rw [if_neg hw, unitV_eq, redP_detEquiv w.1 (c₀.1⁻¹).2]
    exact xiZ_inv_mul _ (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, redMQ_inv_mul (c₀.1⁻¹).2, Matrix.det_one]))
  have hs2 : rhoT Ch sel mu m2 w (LinearEquiv.det (c.1⁻¹).1 : X.Eˣ) *
      xiZ (resChar (mu : Chr X.F X.E X.K) w.1) (redMQ w.1 c.1.1.toLinearMap).det = 1 := by
    unfold rhoT
    rw [if_neg hw, unitV_eq, redP_detEquiv w.1 (c.1⁻¹).2]
    exact xiZ_mul_one _ (by rw [← Matrix.det_mul]; exact (congrArg Matrix.det (redMQ_mul_inv w.1 c.1.2)).trans Matrix.det_one)
  rw [hSc, hSc, hj, e3, phiQ_lawG hq hu _ R.k R.r (cOf R m2) (R.N m2) (cOf R (m2 + 1)) (R.N (m2 + 1)) (R.k + m2) (R.k + (m2 + 1)) a1 a2
    (Nat.le_add_right _ _) (Nat.le_add_right _ _) e' e hr' hr hJi hJc,
    jq_scal hq hq0 _ a2 (Nat.le_add_right _ _) a4 e hr hJc, jq_scal hq hq0 _ a1 (Nat.le_add_right _ _) a3 e' hr' hJi, d1, d2, hlb, hla]
  linear_combination
    (Sc * LocE.PhiQ (qOf w.1) (resChar (mu : Chr X.F X.E X.K) w.1) R.k R.r (cOf R m2) (R.N m2) (cOf R (m2 + 1)) (R.N (m2 + 1))
        (joinCol x₀ y' ∘ₗ (L.h m2 al w).toLinearMap) *
      LocE.lamQB (resChar (mu : Chr X.F X.E X.K) w.1) (R.k + (m2 + 1)) (R.N (m2 + 1)) rc.toLinearMap *
      LocE.lamQB (resChar (mu : Chr X.F X.E X.K) w.1) (R.k + m2) (R.N m2) (((L.h m2 al w)⁻¹ * ri * L.h m2 al w : AutY X R m2)).toLinearMap) *
    ((rhoT Ch sel mu m2 w (LinearEquiv.det (c.1⁻¹).1 : X.Eˣ) * xiZ (resChar (mu : Chr X.F X.E X.K) w.1) (redMQ w.1 c.1.1.toLinearMap).det) * hs1 + hs2)
end Formalism.L2.Ker
