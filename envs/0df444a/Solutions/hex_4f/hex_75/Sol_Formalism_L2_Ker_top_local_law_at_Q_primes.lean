-- Prove2me | solution 1 for Formalism.L2.Ker.top_local_law_at_Q_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:27.874058+00:00
-- url     : https://prove2.me/submissions/3fbbd9b2-5ec2-43db-8df8-7cbe43d98dda

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_5b.hex_1a.Thm_Formalism_L2_Ker_xiZ_unit
import Theorems.hex_e4.hex_79.Thm_Formalism_L2_Ker_scal_law
import Theorems.hex_a6.hex_1b.Thm_Formalism_L2_Ker_redMQ_of
import Theorems.hex_a4.hex_cb.Thm_Formalism_L2_Ker_redMQ_mul_inv
import Theorems.hex_3f.hex_24.Thm_Formalism_L2_Ker_redP_detEquiv
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Ker_unitV_eq
import Theorems.hex_8a.hex_36.Thm_Formalism_L2_Ker_phiQ_law
import Theorems.hex_ac.hex_89.Thm_Formalism_L2_Ker_hq_LLz
import Theorems.hex_32.hex_98.Thm_Formalism_L2_Ker_blkDet_br
import Theorems.hex_82.hex_f2.Thm_Formalism_L2_Ker_det_extGH
import Theorems.hex_be.hex_82.Thm_Formalism_L2_Ker_red_symmQ
import Theorems.hex_ae.hex_e4.Thm_Formalism_L2_Ker_jq_LLz
import Theorems.hex_d4.hex_65.Thm_Formalism_L2_Ker_lamQB_eq
import Theorems.hex_84.hex_b5.Thm_Formalism_L2_Ker_rank_midQ
import Theorems.hex_61.hex_81.Thm_Formalism_L2_Ker_kj_midQ
import Theorems.hex_4a.hex_2a.Thm_Formalism_L2_Ker_rowTy_inv_lamQ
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
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_da.hex_8f.Thm_Formalism_L2_Col_lamQ_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_eb.hex_43.Thm_Formalism_L2_Ker_cOf_topB
import Theorems.hex_78.hex_8c.Thm_Formalism_L2_Ker_qOf_memB
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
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
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {G : ChGlob X R.m} {m2 : ℕ} (hOk : L.Ok Ch sel mu cst G m2) (hU : QUnif sel mu)
    (P : LevFam X.E X.K R.r Pr.vGs) (b : L.β (m2 + 1)) : TopLawQ Ch sel mu cst L P m2 b := by
  intro w hw c h₁ hh₁ κr κt hκr hκt y
  have hm := hOk.hm
  have hwQ : w.1 ∈ QE sel (mu : Chr X.F X.E X.K) := (Finset.mem_union.mp w.2).resolve_left hw
  have hq : ((qOf w.1 : ℕ) : 𝓞 X.E) ∈ w.1.asIdeal := qOf_memB w.1
  have hu := hU w.1 hwQ
  have hq0 := ciQ_ne_zero hu
  have hn' := rank_midQ (R := R) hm
  have hn := rank_X'_eq R
  have hkj := kj_midQ (R := R) hm
  have hr' : R.r ≤ R.N (m2 + 1) := by rw [hn']; exact Nat.le_add_right _ _
  have hgrp : ∀ c' : ↥(GLint X.E (R.N (m2 + 1)) w.1), c' ∈ (L.levQ (m2 + 1) b ⟨w.1, hwQ⟩).H →
      ∃ rr : AutY X R (m2 + 1), rr ∈ LocE.JQ w.1 (qOf w.1) (R.k + (m2 + 1)) (R.N (m2 + 1)) (cOf R (m2 + 1)) ∧
        rr ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp (m2 + 1) w.1) (L.h (m2 + 1) b ⟨w.1, Finset.mem_union_right _ hwQ⟩) ∧
        ∀ x, rr (Loc.inX X.E (R.N (m2 + 1)) (cOf R (m2 + 1)) x) = Loc.inX X.E (R.N (m2 + 1)) (cOf R (m2 + 1)) (c'.1 x) := by
    intro c' h1
    rw [hOk.grpQ (m2 + 1) b ⟨w.1, hwQ⟩, Subgroup.mem_subgroupOf] at h1
    unfold prCat at h1
    obtain ⟨rr, hrr, hx⟩ := h1
    refine ⟨rr, ?_, hrr, hx⟩
    have h2 := hrr.2
    rw [hOk.last_h] at h2
    have h3 : rr ∈ Jat (Pr := Pr) (R := R) cst.sharp (m2 + 1) w.1 := by simpa [MulAut.conj_apply] using h2
    unfold Jat at h3
    rwa [if_neg hw] at h3
  obtain ⟨rc, hJc, hCc, hxc⟩ := hgrp c.1 c.2
  obtain ⟨ri, hJi, -, hxi⟩ := hgrp c.1⁻¹ (Subgroup.inv_mem _ c.2)
  have lC : LLz R.r (redMQ w.1 c.1.1.toLinearMap) := by
    have := jq_LLz hq hq0 hJc hxc
    rwa [hkj] at this
  have lB : LLz R.r (redMQ w.1 (c.1⁻¹).1.toLinearMap) := by
    have := jq_LLz hq hq0 hJi hxi
    rwa [hkj] at this
  have h2 : redMQ w.1 (c.1⁻¹).1.toLinearMap * redMQ w.1 c.1.1.toLinearMap = 1 := redMQ_mul_inv w.1 c.1.2
  obtain ⟨hH', hlamR⟩ := rowTy_inv_lamQ Ch sel mu P w hw (h₁ w) hh₁
  have lA : LLz R.r ((h₁ w : GL _ _) : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) := hq_LLz hH'
  have lAi : LLz R.r (((h₁ w)⁻¹ : GL _ _) : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) :=
    hq_LLz (Subgroup.inv_mem _ hH')
  have h1 : (((h₁ w)⁻¹ : GL _ _) : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) * ((h₁ w : GL _ _) : Matrix _ _ _) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hA := red_symmQ κr.2 hκr
  have hs1 : rhoS Ch sel mu (m2 + 1) w (LinearEquiv.det (c.1⁻¹).1 : X.Eˣ) =
      xiZ (resChar (mu : Chr X.F X.E X.K) w.1)⁻¹ (redMQ w.1 (c.1⁻¹).1.toLinearMap).det := by
    unfold rhoS
    rw [if_neg hw, unitV_eq, redP_detEquiv w.1 (c.1⁻¹).2]
  have hs2 : rhoT Ch sel mu (m2 + 1) w (LinearEquiv.det κt.1 : X.Eˣ) =
      xiZ (resChar (mu : Chr X.F X.E X.K) w.1)
        (((h₁ w)⁻¹ : GL _ _) : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)).det := by
    unfold rhoT
    rw [if_neg hw, unitV_eq, redP_detEquiv w.1 κt.2, redMQ_of w.1 κt.1.toLinearMap _ hκt, ← Pi.inv_apply, ← map_inv, det_extGH]
    rfl
  have hl1 : (((((rowTy Ch sel mu P).inv w).lam ⟨h₁ w, hh₁⟩)⁻¹ : X.Kˣ) : X.K) =
      (xiZ (resChar (mu : Chr X.F X.E X.K) w.1)
        (((h₁ w : GL _ _) : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)).submatrix (brI hn) (brI hn)).det)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, hlamR, lamQ_apply, ← xiZ_unit, blkDet_br hn]
  have hl2 : ((((L.levQ (m2 + 1) b ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩).lam c)⁻¹ : X.Kˣ) : X.K) =
      xiZ (resChar (mu : Chr X.F X.E X.K) w.1) ((redMQ w.1 c.1.1.toLinearMap).submatrix (brI hn') (brI hn')).det := by
    rw [Units.val_inv_eq_inv_val, hOk.chrQ (m2 + 1) b ⟨w.1, hwQ⟩ c rc hCc hxc]
    unfold chiInv
    rw [hOk.last_h]
    have hrange : Finset.range (cOf R (m2 + 1) - 1) = ∅ := by
      rw [cOf_topB hm]
      rfl
    have hn1 : Loc.n1Arg rc = 0 := by
      unfold Loc.n1Arg
      rw [hrange, Finset.sum_empty]
    have hone : ((1 : AutY X R (m2 + 1))⁻¹ * rc * 1 : AutY X R (m2 + 1)) = rc := by simp
    rw [hn1, hOk.cst_ok.psi_int _ 0 ciIntAt_zero, inv_one, one_mul, hone]
    unfold lamRow
    rw [if_neg hw, lamQB_eq _ hkj hn' c.1.2 hxc, inv_inv]
  have hP1 : PhiTop Ch mu cst.sharp m2 w.1 (κr.1.symm.toLinearMap ∘ₗ y ∘ₗ (c.1⁻¹).1.toLinearMap ∘ₗ
        LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) =
      xiZ (resChar (mu : Chr X.F X.E X.K) w.1)
          (((h₁ w : GL _ _) : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)).submatrix
            (Fin.castLE (r_le_X' R)) (Fin.castLE (r_le_X' R))).det *
        xiZ (resChar (mu : Chr X.F X.E X.K) w.1) ((redMQ w.1 (c.1⁻¹).1.toLinearMap).submatrix (Fin.castLE hr') (Fin.castLE hr')).det *
        PhiTop Ch mu cst.sharp m2 w.1 (y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) := by
    unfold PhiTop
    rw [if_neg hw]
    exact phiQ_law hq hu _ R.k R.r (cOf R (m2 + 1)) (R.N (m2 + 1)) (R.N R.m - 1) (cOf_topB hm) hr' (r_le_X' R)
      (c.1⁻¹).2 ((GLint X.E (R.N R.m - 1) w.1).inv_mem κr.2) _ _ _ hA lA lAi lB lC h1 h2 y
  have hS := scal_law (resChar (mu : Chr X.F X.E X.K) w.1) hn hn' (r_le_X' R) hr' _ _ _ _ lA lC h1 h2
  rw [hs1, hs2, hl1, hl2, hP1, ← hS]
  ring
end Formalism.L2.Ker
