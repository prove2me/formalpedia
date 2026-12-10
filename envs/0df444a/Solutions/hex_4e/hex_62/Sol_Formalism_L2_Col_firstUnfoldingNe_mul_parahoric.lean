-- Prove2me | solution 1 for Formalism.L2.Col.firstUnfoldingNe_mul_parahoric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:18:17.472419+00:00
-- url     : https://prove2.me/submissions/e908f2b2-4792-4259-a470-a61f0fac5576

import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_91.hex_86.Def_Formalism_LocalToGlobal_Columns_ExistsNeZeroOfFirstUnfoldingNeZero
import Theorems.hex_ef.hex_f7.Thm_Formalism_L2_Col_twLocChar_mul_unit
import Theorems.hex_60.hex_fc.Thm_Formalism_L2_Col_firstUnfolding_const_mul
import Theorems.hex_ba.hex_bd.Thm_Formalism_L2_Col_exists_ne_zero_of_firstUnfolding_ne_zero
import Theorems.hex_2f.hex_b4.Thm_Formalism_L2_Col_twPhiAt_Q
import Theorems.hex_2e.hex_99.Thm_Formalism_L2_Col_twOmPhi_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_f3.hex_ab.Thm_Formalism_L2_Col_twJat_Q
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_d2.hex_fd.Thm_Formalism_L2_Ker_intAt_det
import Theorems.hex_32.hex_b7.Thm_Formalism_L2_Ker_intAt_det_inv
import Theorems.hex_28.hex_de.Thm_Formalism_L2_Ker_phiQ_law_lam
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {i : ℕ} (hi : i + 2 ≤ R.m) {P : rowSG Pr sel mu} (hP : P.1 ∉ Pr.vGs) (hd : TwDegOne X P.1) (hsq : cst.sq P ≠ 0)
    {hal : AutY X R i} {h κ : AutY X R (i + 1)} (hκ : κ ∈ Jat (Pr := Pr) cst.sharp (i + 1) P.1)
    (H : FiniteSumNonzeroLargeDepth Ch sel mu cst i P hal h) : FiniteSumNonzeroLargeDepth Ch sel mu cst i P hal (h * κ) := by
  have hJ : κ ∈ LocE.JQ P.1 (qOf P.1) (R.k + (i + 1)) (R.N (i + 1)) (cOf R (i + 1)) := by
    rw [← twJat_Q cst.sharp (i + 1) hP]; exact hκ
  have hr := R.two_le_m

  have hlaw : ∀ g : AutY X R (i + 1), g ∈ LocE.JQ P.1 (qOf P.1) (R.k + (i + 1)) (R.N (i + 1)) (cOf R (i + 1)) →
      ∀ y, PhiAt Ch mu cst.sharp i P.1 (g.toLinearMap ∘ₗ y) =
        ((LocE.unitV (resChar (mu : Chr X.F X.E X.K) P.1) ((LinearEquiv.det g : X.Eˣ) : X.E) *
          LocE.lamQB (resChar (mu : Chr X.F X.E X.K) P.1) (R.k + (i + 1)) (R.N (i + 1)) g.toLinearMap) *
        (LocE.unitV (resChar (mu : Chr X.F X.E X.K) P.1) ((LinearEquiv.det (1 : AutY X R i) : X.Eˣ) : X.E) *
          LocE.lamQB (resChar (mu : Chr X.F X.E X.K) P.1) (R.k + i) (R.N i) (1 : AutY X R i).toLinearMap)) *
        PhiAt Ch mu cst.sharp i P.1 y := by
    intro g hg y
    rw [twPhiAt_Q cst.sharp i hP]
    have e1 : g.toLinearMap ∘ₗ y = g.toLinearMap ∘ₗ y ∘ₗ (1 : AutY X R i).toLinearMap := LinearMap.ext fun _ => rfl
    rw [e1]
    refine Formalism.L2.Ker.phiQ_law_lam (ciQ_mem P.1) hd.2 _ R.k R.r (cOf R i) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) (R.k + i) (R.k + (i + 1))
      (by omega) (by omega) ?_ ?_ ?_ ?_ (Subgroup.one_mem _) hg y
    · unfold Ranks.N; have := Nat.le_mul_of_pos_right i (show 0 < R.t + 1 by omega); omega
    · unfold Ranks.N; have := Nat.le_mul_of_pos_right (i + 1) (show 0 < R.t + 1 by omega); omega
    · unfold cOf Ranks.r; omega
    · unfold cOf Ranks.r; omega
  obtain ⟨A₀, B₀, hH⟩ := H
  refine ⟨A₀, B₀, fun A' B' hA hB hz => ?_⟩
  have hne := hH A' B' hA hB
  obtain ⟨xj, hxj⟩ := Function.ne_iff.1 hne
  set c' : LocCst X (rowSG Pr sel mu) := { cst with A := A', B := B' } with hc'

  set Ψ : Loc.SF X.E X.K (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)) :=
    fun x => PhiAt Ch mu cst.sharp i P.1 (h.symm.toLinearMap ∘ₗ x ∘ₗ hal.toLinearMap) with hΨ
  have hOm0 : omPhi Ch sel mu c' i P hal h = fun x => twOmS (Ch := Ch) c' i P hal h * Ψ x := funext fun x => twOmPhi_eq c' i P hal h x
  set F : X.K := (LocE.unitV (resChar (mu : Chr X.F X.E X.K) P.1) ((LinearEquiv.det κ⁻¹ : X.Eˣ) : X.E) *
          LocE.lamQB (resChar (mu : Chr X.F X.E X.K) P.1) (R.k + (i + 1)) (R.N (i + 1)) κ⁻¹.toLinearMap) *
        (LocE.unitV (resChar (mu : Chr X.F X.E X.K) P.1) ((LinearEquiv.det (1 : AutY X R i) : X.Eˣ) : X.E) *
          LocE.lamQB (resChar (mu : Chr X.F X.E X.K) P.1) (R.k + i) (R.N i) (1 : AutY X R i).toLinearMap) with hFdef
  have hOm1 : omPhi Ch sel mu c' i P hal (h * κ) = fun x => (twOmS (Ch := Ch) c' i P hal (h * κ) * F) * Ψ x := by
    funext x
    rw [twOmPhi_eq c' i P hal (h * κ) x, mul_assoc]
    congr 1
    have e2 : (h * κ).symm.toLinearMap ∘ₗ x ∘ₗ hal.toLinearMap = κ⁻¹.toLinearMap ∘ₗ (h.symm.toLinearMap ∘ₗ x ∘ₗ hal.toLinearMap) :=
      LinearMap.ext fun _ => rfl
    rw [e2]
    exact hlaw κ⁻¹ (inv_mem hJ) _
  have hE0 : E1at Ch sel mu c' i P hal h xj = twOmS (Ch := Ch) c' i P hal h * Loc.E1 (c'.psi P) (LocE.valsQ X.E (qOf P.1) c'.A c'.B)
      (((qOf P.1 : X.K) ^ c'.B)⁻¹) Ψ xj := by
    unfold E1at
    rw [hOm0, firstUnfolding_const_mul]
  have hE1 : E1at Ch sel mu c' i P hal (h * κ) xj = (twOmS (Ch := Ch) c' i P hal (h * κ) * F) * Loc.E1 (c'.psi P) (LocE.valsQ X.E (qOf P.1) c'.A c'.B)
      (((qOf P.1 : X.K) ^ c'.B)⁻¹) Ψ xj := by
    unfold E1at
    rw [hOm1, firstUnfolding_const_mul]
  have h0 := hE0 ▸ hxj
  have hS := right_ne_zero_of_mul h0
  have hM := left_ne_zero_of_mul h0

  obtain ⟨x0, hx0⟩ := exists_ne_zero_of_firstUnfolding_ne_zero _ _ _ Ψ xj hS
  have hF : F ≠ 0 := by
    intro hF0
    apply hx0
    have e3 : h.symm.toLinearMap ∘ₗ x0 ∘ₗ hal.toLinearMap = κ.toLinearMap ∘ₗ (κ⁻¹.toLinearMap ∘ₗ (h.symm.toLinearMap ∘ₗ x0 ∘ₗ hal.toLinearMap)) :=
      LinearMap.ext fun v => by simp
    show PhiAt Ch mu cst.sharp i P.1 (h.symm.toLinearMap ∘ₗ x0 ∘ₗ hal.toLinearMap) = 0
    rw [e3, hlaw κ hJ, hlaw κ⁻¹ (inv_mem hJ), ← hFdef, hF0, zero_mul, mul_zero]

  have hMk : twOmS (Ch := Ch) c' i P hal (h * κ) ≠ 0 := by
    unfold twOmS at hM ⊢
    have hA1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hM))
    have hA2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hM))
    have hA3 := right_ne_zero_of_mul (left_ne_zero_of_mul hM)
    have hκG : κ ∈ GLint X.E (R.N (i + 1) + cOf R (i + 1)) P.1 := hJ.1
    have hmu : muAt Ch sel mu c' i P (LinearEquiv.det (h * κ) : X.Eˣ) ≠ 0 := by
      have e4 : ((LinearEquiv.det (h * κ) : X.Eˣ) : X.E) = ((LinearEquiv.det h : X.Eˣ) : X.E) * ((LinearEquiv.det κ : X.Eˣ) : X.E) := by
        rw [map_mul, Units.val_mul]
      rw [e4]
      exact twLocChar_mul_unit _ _ _ (Units.ne_zero _) (Formalism.L2.Ker.intAt_det κ hκG) (Formalism.L2.Ker.intAt_det_inv κ hκG) (fun h0 => hA2 (by unfold muAt; rw [h0, inv_zero]))
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hA1 (inv_ne_zero hmu)) hA3) (zpow_ne_zero _ hsq)
  have hz' := congrFun hz xj
  rw [hE1] at hz'
  exact mul_ne_zero (mul_ne_zero hMk hF) hS hz'
end Formalism.L2.Col
