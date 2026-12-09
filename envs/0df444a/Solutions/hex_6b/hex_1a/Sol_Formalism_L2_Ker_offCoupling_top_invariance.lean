-- Prove2me | solution 1 for Formalism.L2.Ker.offCoupling_top_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:37:50.740526+00:00
-- url     : https://prove2.me/submissions/1551c3f9-4f37-425a-ba17-af05d8286c70

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_52.hex_77.Thm_Formalism_L2_Ker_frsF_isFr
import Theorems.hex_a8.hex_82.Thm_Formalism_L2_Ker_mul_regroup_inv
import Theorems.hex_b6.hex_46.Thm_Formalism_L2_Ker_fourierTwist_add_integral_of_Q
import Theorems.hex_04.hex_61.Thm_Formalism_L2_Ker_coupling_index_scaled_mem_local
import Theorems.hex_db.hex_05.Thm_Formalism_L2_Ker_modulus_div_prime_pow_integral
import Theorems.hex_1e.hex_00.Thm_Formalism_L2_Ker_funLeft_basis_mem_std_lattice
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_af.hex_55.Thm_Formalism_L2_Col_Deco_Ok_hasLift
import Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_Deco_liftFr_spec
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_7a.hex_86.Thm_Formalism_L2_Col_ciSingle_mem
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_df.hex_19.Thm_Formalism_L2_Ker_fourierTwist_add_integral
import Theorems.hex_18.hex_7e.Thm_Formalism_L2_Ker_intAt_natCast_kernel_local_factors
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_eb.hex_6b.Thm_Formalism_L2_Ker_representative_mem
import Theorems.hex_5d.hex_f4.Thm_Formalism_L2_Ker_tilde_lattice_restrict_mem
import Theorems.hex_3e.hex_db.Thm_Formalism_L2_Ker_ybSet_props2
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {u : Pr.Word}
namespace Formalism.L2.Ker
theorem _root_.solution {m2 : ℕ} (h2 : TopInvAt Ch sel mu cst m2) (hPr : Pr.Ok) (hcst : cst.Ok)
    (hDQ : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P) (hR : PosT sel mu u)
    (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (d : RowPt Pr R sel mu) (hYm : Y ∈ ybSet sel mu cst p.deco.1.N)
    (x w0 : HomE X.E (R.N (m2 + 1)) (R.N R.m)) (hw0 : w0 ∈ homAt (rowSG Pr sel mu) p.deco.1.N (tilQ sel mu u d).1.N) :
    offCpl2 Ch sel mu cst m2 p Y d (x + ((cBof sel mu cst u : ℕ) : 𝓞 X.E) • w0) = offCpl2 Ch sel mu cst m2 p Y d x := by
  have hTc : ∀ Q : Pr.vT u, cO X.E (Pr.piT u) ∉ Q.1.asIdeal := conj_piT_notMem hPr u
  have hGc : ∀ w : rowSG Pr sel mu, Pr.piT u ∉ w.1.asIdeal := fun w hw =>
    ((hR ⟨w.1, (mem_divs (hPr.piT_ne_zero u) w.1).2 hw⟩).sg w).1 rfl
  have hfr := frsF_isFr sel mu p
  unfold offCpl2
  refine Finset.prod_congr rfl fun w _ => ?_
  have hgr : ∀ v, d.1.liftFr w v ∈ localization₂ w.1.asIdeal d.1.N ↔ v ∈ stdAt X.E (R.N R.m - 1) w.1 :=
    (Deco.liftFr_spec (d.2.hasLift w)).1
  have hpi : IntAt w.1 (((Pr.piT u : 𝓞 X.E) : X.E))⁻¹ := by
    have := IntAt.div_of_notMem (intAt_natCast_kernel_local_factors w.1 1) (hGc w)
    simpa using this
  have hW : ∀ v : Sp X.E (R.N (m2 + 1)), v ∈ stdAt X.E (R.N (m2 + 1)) w.1 →
      (d.1.liftFr w).symm (prXp X.E R (w0 (frsF sel mu p w v))) ∈ stdAt X.E (R.N R.m - 1) w.1 ∧
        IntAt w.1 (atNL X.E (R.N R.m) (R.N R.m - 1) (w0 (frsF sel mu p w v))) := by
    intro v hv
    have h1' : frsF sel mu p w v ∈ localization₂ w.1.asIdeal p.deco.1.N := (hfr w v).2 hv
    have h2' : w0 (frsF sel mu p w v) ∈ localization₂ w.1.asIdeal (tilQ sel mu u d).1.N := hw0 w.1 w.2 _ h1'
    have h3 := tilde_lattice_restrict_mem (N_m_succ R) (ST := Pr.vT u) (Pr.piT u) d hTc hGc
      (fun i : Fin ((R.N R.m - 1) + 0) => (⟨i.1, by have := i.2; omega⟩ : Fin (R.N R.m))) (fun _ => rfl) w.1 _ h2'
    refine ⟨?_, h3.2⟩
    apply (hgr _).1
    rw [LinearEquiv.apply_symm_apply]
    exact h3.1
  congr 1
  · simp only [LinearMap.add_comp, LinearMap.comp_add]
    refine h2 w _ _ fun s l => ?_
    have e2 : ((d.1.liftFr w).symm.toLinearMap ∘ₗ prXp X.E R ∘ₗ (((cBof sel mu cst u : ℕ) : 𝓞 X.E) • w0) ∘ₗ
        (frsF sel mu p w).toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) (Pi.single s 1) l =
        ((cBof sel mu cst u : ℕ) : X.E) * ((d.1.liftFr w).symm (prXp X.E R (w0 (frsF sel mu p w
          (LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))) (Pi.single s 1)))))) l := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply]
      rw [← algebraMap_smul X.E (((cBof sel mu cst u : ℕ) : 𝓞 X.E)), map_smul, map_smul, Pi.smul_apply, smul_eq_mul, map_natCast]
    rw [e2, ← mul_assoc]
    have h4 := modulus_div_prime_pow_integral sel mu cst (u := u) w 1 hcst.B_pos
    rw [pow_one] at h4
    exact h4.mul ((ciMem_stdAt w.1 _).1 (hW _ (funLeft_basis_mem_std_lattice _ _ w.1 s)).1 l)
  · simp only [LinearMap.add_comp, LinearMap.comp_add]
    have hζ : ∀ b : ℕ, b ≤ cst.B → ∀ v : Sp X.E (R.N (m2 + 1)), ((qOf w.1 : X.E) ^ b) • v ∈ stdAt X.E (R.N (m2 + 1)) w.1 →
        IntAt w.1 (((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ
          (((cBof sel mu cst u : ℕ) : 𝓞 X.E) • w0) ∘ₗ (frsF sel mu p w).toLinearMap) v) := by
      intro b hb v hv
      have hI := (hW _ hv).2
      have hq0 : (qOf w.1 : X.E) ^ b ≠ 0 := pow_ne_zero _ (by exact_mod_cast (qOf_pos w.1).ne')
      have e3 : atNL X.E (R.N R.m) (R.N R.m - 1) (w0 (frsF sel mu p w (((qOf w.1 : X.E) ^ b) • v))) =
          (qOf w.1 : X.E) ^ b * atNL X.E (R.N R.m) (R.N R.m - 1) (w0 (frsF sel mu p w v)) := by
        rw [map_smul, map_smul, map_smul, smul_eq_mul]
      rw [e3] at hI
      have e4 : ((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ
          (((cBof sel mu cst u : ℕ) : 𝓞 X.E) • w0) ∘ₗ (frsF sel mu p w).toLinearMap) v =
          (((Pr.piT u : 𝓞 X.E) : X.E))⁻¹ * ((((qOf w.1 : X.E) ^ b)⁻¹ * ((cBof sel mu cst u : ℕ) : X.E)) *
            ((qOf w.1 : X.E) ^ b * atNL X.E (R.N R.m) (R.N R.m - 1) (w0 (frsF sel mu p w v)))) := by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, smul_eq_mul]
        rw [← algebraMap_smul X.E (((cBof sel mu cst u : ℕ) : 𝓞 X.E)), map_smul, smul_eq_mul, map_natCast]
        congr 1
        exact mul_regroup_inv _ _ _ hq0
      rw [e4]
      exact hpi.mul ((modulus_div_prime_pow_integral sel mu cst (u := u) w b hb).mul hI)
    have hs : ∀ i : Fin (R.N (m2 + 1)), ((qOf w.1 : X.E) ^ 0) • (Pi.single i (1 : X.E) : Sp X.E (R.N (m2 + 1))) ∈ stdAt X.E (R.N (m2 + 1)) w.1 := by
      intro i
      rw [pow_zero, one_smul]
      exact ciSingle_mem i
    by_cases hw : w.1 ∈ Pr.vGs
    · obtain ⟨hne, -, hqm⟩ := ybSet_props2 sel mu cst hYm w hw
      have hq : ((qOf w.1 : ℕ) : X.E) • (frsF sel mu p w).symm (repY Y) ∈ stdAt X.E (R.N (m2 + 1)) w.1 := by
        rw [← LinearEquiv.map_smul]
        apply (hfr w _).1
        rw [LinearEquiv.apply_symm_apply]
        exact hqm _ (representative_mem hne)
      refine fourierTwist_add_integral sel mu cst hcst w hw _ _ _ (fun i => hζ 0 (Nat.zero_le _) _ (hs i)) (hζ 1 hcst.B_pos _ ?_) hq
      rw [pow_one]
      exact hq
    · obtain ⟨hne, hqm⟩ := coupling_index_scaled_mem_local sel mu cst hYm w hw
      have hq : ((qOf w.1 : X.E) ^ cst.M) • (frsF sel mu p w).symm (repY Y) ∈ stdAt X.E (R.N (m2 + 1)) w.1 := by
        rw [← LinearEquiv.map_smul]
        apply (hfr w _).1
        rw [LinearEquiv.apply_symm_apply]
        exact hqm _ (representative_mem hne)
      exact fourierTwist_add_integral_of_Q sel mu cst hcst w hw (hDQ w hw) _ _ _ (fun i => hζ 0 (Nat.zero_le _) _ (hs i)) (hζ cst.M hcst.M_le_B _ hq) hq
end Formalism.L2.Ker
