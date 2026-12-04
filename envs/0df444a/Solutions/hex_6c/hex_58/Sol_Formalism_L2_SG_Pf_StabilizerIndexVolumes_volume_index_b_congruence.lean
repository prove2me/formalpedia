-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:08:57.706724+00:00
-- url     : https://prove2.me/submissions/f7268df3-cb55-4f65-83cb-5145f9788a10

import Mathlib
import Definitions.hex_8c.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply
import Definitions.hex_78.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_GramBlockUnit
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Definitions.hex_49.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBStable
import Definitions.hex_c0.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBBounded
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Theorems.hex_78.hex_8f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_conjT
import Theorems.hex_a3.hex_6f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_gram_gg_unit
import Theorems.hex_71.hex_f6.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_UU_isom
import Theorems.hex_07.hex_6e.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_UU_mul
import Theorems.hex_86.hex_9b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_UU_one
import Theorems.hex_f9.hex_d3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_UU_sub_one
import Theorems.hex_e8.hex_3b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_frame
import Theorems.hex_2e.hex_ff.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_conj_sub_one
import Theorems.hex_7c.hex_6f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_orth
import Theorems.hex_23.hex_fa.Thm_P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_orth__80dd231a048f
import Theorems.hex_ca.hex_04.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_Xa
import Theorems.hex_43.hex_75.Thm_P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_Xa__d5224005b62d
import Theorems.hex_15.hex_b1.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_lat
import Theorems.hex_b0.hex_f4.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_inv_of
import Theorems.hex_77.hex_fb.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_div_int
import Theorems.hex_b7.hex_0a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_div_int_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ef.hex_d8.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_den_mat
import Theorems.hex_28.hex_63.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_add
import Theorems.hex_ac.hex_92.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_matmul
import Theorems.hex_52.hex_23.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_nat_mul
import Theorems.hex_7b.hex_1a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_neg
import Theorems.hex_92.hex_08.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_one
import Theorems.hex_25.hex_da.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_zero
import Theorems.hex_61.hex_f1.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lat_fun_bdd
import Theorems.hex_7a.hex_0e.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lat_smul_mem
import Theorems.hex_b7.hex_40.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_conjT
import Theorems.hex_61.hex_b2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_det
import Theorems.hex_7e.hex_0c.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_inv
import Theorems.hex_97.hex_16.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_mul
import Theorems.hex_b3.hex_d8.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_nat_smul_mem
import Theorems.hex_5a.hex_ac.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_ptMat_det
import Theorems.hex_8b.hex_4f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_isom
import Theorems.hex_aa.hex_f0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sgnM_sq
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det
import Theorems.hex_64.hex_80.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_inv
import Theorems.hex_4c.hex_0d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_mul
import Theorems.hex_ec.hex_77.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_sgn
import Theorems.hex_7d.hex_d9.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_zhatOM_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_86.hex_15.Thm_P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72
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
noncomputable section
open scoped Classical
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (D : D7) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
    (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
    (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) :
    BCong D u u' F0 what₂ δ M := by
  intro hyps _ t w F' L U _ _ hN hG
  obtain ⟨_, _, hL, hU, hZ⟩ := hN
  have hlat : Submodule.IsLattice D.host.E t.lam := (hyps.2.2.2.2.2.1 t.lam t.mem).1.1
  set Z : MatR D := Zhat F0 F'.fl with hZdef
  have hZ1 : Z * sgnM D.R.rS = L * ptMat w * U := by rw [← zhatOM_eq]; exact hZ
  have hLi : L⁻¹ * L = 1 := nonsing_inv_mul _ (by rw [lo_det hL]; exact isUnit_one)
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv _ (by rw [lo_det hL]; exact isUnit_one)
  have hUi : U * U⁻¹ = 1 := mul_nonsing_inv _ (by rw [up_det hU]; exact isUnit_one)
  have hZe : Z = L * ptMat w * U * sgnM D.R.rS := by
    rw [← hZ1, Matrix.mul_assoc, sgnM_sq, Matrix.mul_one]
  have hZu : IsUnit Z.det := by
    rw [isUnit_iff_ne_zero, hZe, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, lo_det hL, up_det hU, one_mul,
      mul_one]
    refine mul_ne_zero (ptMat_det w) ?_
    intro h0
    have := congrArg Matrix.det (sgnM_sq (K := D.host.E) (r := D.R.rS))
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hZi : Z⁻¹ * Z = 1 := nonsing_inv_mul _ hZu
  have hZZ : Z * Z⁻¹ = 1 := mul_nonsing_inv _ hZu
  have hZtu : IsUnit Z.conjTranspose.det := by rw [Matrix.det_conjTranspose]; exact hZu.star
  have hGr : IsUnit (gramOf (gg F0 F'.fl)).det :=
    gram_gg_unit F0 F'.fl (star_natCast _) (star_natCast _) hZu hG

  obtain ⟨mc, hmc0, hmc⟩ := lat_fun_bdd t.lam hlat (coordL (gg F0 F'.fl))
  have hmgm : ∀ m, ∃ k : ℕ, k ≠ 0 ∧ (k : D.host.E) • gg F0 F'.fl m ∈ t.lam := fun m => lat_smul_mem t.lam hlat _
  choose mm hmm0 hmmL using hmgm
  set mg : ℕ := ∏ m, mm m with hmg
  have hmg0 : mg ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hmm0 m
  have hmgL : ∀ m, (mg : D.host.E) • gg F0 F'.fl m ∈ t.lam := by
    intro m
    have : (mg : D.host.E) • gg F0 F'.fl m =
        ((∏ j ∈ Finset.univ.erase m, mm j : ℕ) : D.host.E) • ((mm m : D.host.E) • gg F0 F'.fl m) := by
      rw [smul_smul, hmg, ← Finset.mul_prod_erase Finset.univ mm (Finset.mem_univ m)]; push_cast; ring_nf
    rw [this]; exact nat_smul_mem _ _ (hmmL m)
  obtain ⟨dL, hdL0, hdL⟩ := den_mat L
  obtain ⟨dLi, hdLi0, hdLi⟩ := den_mat L⁻¹
  obtain ⟨dZ, hdZ0, hdZ⟩ := den_mat Z
  obtain ⟨dZi, hdZi0, hdZi⟩ := den_mat Z⁻¹
  set q := mc * mg with hq
  have hq0 : q ≠ 0 := mul_ne_zero hmc0 hmg0
  set k1 := dL * 1 * dLi with hk1
  set k2 := dZi * (dL * 1 * dLi) * dZ with hk2
  set N := q * k1 * k2 with hNdef
  have hN0 : N ≠ 0 := by
    simp only [hNdef, hk1, hk2]
    exact mul_ne_zero (mul_ne_zero hq0 (by positivity)) (by positivity)
  have hNE : (N : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hN2 : ((N : ℕ) : D.host.E) = ((q * k2 * k1 : ℕ) : D.host.E) := by congr 1; simp only [hNdef]; ring
  refine ⟨N, hN0, ?_⟩
  intro a ha hcong
  obtain ⟨haLo, b, hbUp, hab⟩ := ha
  set A : MatR D := (a : MatR D) with hAdef

  set X0 : MatR D := fun i j => (A i j - (1 : MatR D) i j) / (N : D.host.E) with hX0def
  have hX0 : SI 1 X0 := fun i j => by rw [Nat.cast_one, one_mul]; exact hcong i j
  have hA1 : A - 1 = (N : D.host.E) • X0 := by
    funext i j
    show A i j - (1 : MatR D) i j = (N : D.host.E) * ((A i j - (1 : MatR D) i j) / (N : D.host.E))
    field_simp
  have hAint : ∀ i j, IntE (A i j) := by
    intro i j
    have e : A i j = (1 : MatR D) i j + (N : D.host.E) * X0 i j := by
      have := congrFun (congrFun hA1 i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [← this]; ring
    rw [e]
    refine intE_add ?_ (intE_nat_mul N (by simpa using hX0 i j))
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact intE_one
    · rw [Matrix.one_apply_ne hij]; exact intE_zero
  have hAdet : A.det = 1 := lo_det haLo
  have hAu : IsUnit A.det := by rw [hAdet]; exact isUnit_one
  have hAiA : A⁻¹ * A = 1 := nonsing_inv_mul _ hAu
  have hAAi : A * A⁻¹ = 1 := mul_nonsing_inv _ hAu
  have hAiint : SI 1 A⁻¹ := fun i j => by rw [Nat.cast_one, one_mul]; exact intE_inv_of hAdet hAint i j
  set X1 : MatR D := -(A⁻¹ * X0) with hX1def
  have hX1 : SI 1 X1 := fun i j => by
    have h := intE_matmul hAiint hX0 i j
    rw [Nat.cast_mul, Nat.cast_one, one_mul] at h
    rw [Nat.cast_one, one_mul, hX1def, Matrix.neg_apply]
    exact intE_neg (by simpa using h)
  have hAi1 : A⁻¹ - 1 = (N : D.host.E) • X1 := by
    have e : A⁻¹ - 1 = -(A⁻¹ * (A - 1)) := by rw [Matrix.mul_sub, hAiA, Matrix.mul_one]; abel
    rw [e, hA1, Matrix.mul_smul, hX1def, smul_neg]

  have hLAL : IsLoUni (L * A * L⁻¹) := lo_mul (lo_mul hL haLo) (lo_inv hL)
  have hLAiL : IsLoUni (L * A⁻¹ * L⁻¹) := lo_mul (lo_mul hL (lo_inv haLo)) (lo_inv hL)
  set P : MatR D := (L * A * L⁻¹).conjTranspose with hPdef
  set Pinv : MatR D := (L * A⁻¹ * L⁻¹).conjTranspose with hPinvdef
  set P' : MatR D := Z⁻¹ * (L * A⁻¹ * L⁻¹) * Z with hP'def
  set P'inv : MatR D := Z⁻¹ * (L * A * L⁻¹) * Z with hP'invdef
  have hPu : IsUpUni P := up_conjT hLAL
  have hwb : ptMat w * b = A⁻¹ * ptMat w := by
    have := congrArg (fun X => A⁻¹ * X) hab
    simp only [← Matrix.mul_assoc, hAiA, Matrix.one_mul] at this
    exact this
  have key : Z * (sgnM D.R.rS * (U⁻¹ * b * U) * sgnM D.R.rS) = L * A⁻¹ * L⁻¹ * Z := by
    have h1 : ∀ X : MatR D, sgnM D.R.rS * (sgnM D.R.rS * X) = X := fun X => by
      rw [← Matrix.mul_assoc, sgnM_sq, Matrix.one_mul]
    have h2 : ∀ X : MatR D, U * (U⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, hUi, Matrix.one_mul]
    have h3 : ∀ X : MatR D, L⁻¹ * (L * X) = X := fun X => by rw [← Matrix.mul_assoc, hLi, Matrix.one_mul]
    have h4 : ∀ X : MatR D, ptMat w * (b * X) = A⁻¹ * (ptMat w * X) := fun X => by
      rw [← Matrix.mul_assoc, hwb, Matrix.mul_assoc]
    rw [hZe]
    simp only [Matrix.mul_assoc, h1, h2, h3, h4]
  have hP'eq : P' = sgnM D.R.rS * (U⁻¹ * b * U) * sgnM D.R.rS := by
    rw [hP'def, Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hZi, Matrix.one_mul]
  have hP'u : IsUpUni P' := by rw [hP'eq]; exact up_sgn (up_mul (up_mul (up_inv hU) hbUp) hU)
  have hPP : P * Pinv = 1 := by
    rw [hPdef, hPinvdef, ← Matrix.conjTranspose_mul]
    have : L * A⁻¹ * L⁻¹ * (L * A * L⁻¹) = 1 := by
      calc L * A⁻¹ * L⁻¹ * (L * A * L⁻¹) = L * (A⁻¹ * ((L⁻¹ * L) * A)) * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLi, Matrix.one_mul, hAiA, Matrix.mul_one, hLL]
    rw [this, Matrix.conjTranspose_one]
  have hPP' : Pinv * P = 1 := by
    rw [hPdef, hPinvdef, ← Matrix.conjTranspose_mul]
    have : L * A * L⁻¹ * (L * A⁻¹ * L⁻¹) = 1 := by
      calc L * A * L⁻¹ * (L * A⁻¹ * L⁻¹) = L * (A * ((L⁻¹ * L) * A⁻¹)) * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLi, Matrix.one_mul, hAAi, Matrix.mul_one, hLL]
    rw [this, Matrix.conjTranspose_one]
  have hQQ : P' * P'inv = 1 := by
    calc P' * P'inv = Z⁻¹ * (L * (A⁻¹ * ((L⁻¹ * (Z * Z⁻¹) * L) * A)) * L⁻¹) * Z := by
          simp only [hP'def, hP'invdef, Matrix.mul_assoc]
      _ = 1 := by rw [hZZ, Matrix.mul_one, hLi, Matrix.one_mul, hAiA, Matrix.mul_one, hLL, Matrix.mul_one, hZi]
  have hQQ' : P'inv * P' = 1 := by
    calc P'inv * P' = Z⁻¹ * (L * (A * ((L⁻¹ * (Z * Z⁻¹) * L) * A⁻¹)) * L⁻¹) * Z := by
          simp only [hP'def, hP'invdef, Matrix.mul_assoc]
      _ = 1 := by rw [hZZ, Matrix.mul_one, hLi, Matrix.one_mul, hAAi, Matrix.mul_one, hLL, Matrix.mul_one, hZi]
  have hZrel : P.conjTranspose * Z * P' = Z := by
    rw [hPdef, Matrix.conjTranspose_conjTranspose, hP'def]
    calc L * A * L⁻¹ * Z * (Z⁻¹ * (L * A⁻¹ * L⁻¹) * Z) = L * (A * ((L⁻¹ * ((Z * Z⁻¹) * L)) * A⁻¹)) * L⁻¹ * Z := by
          simp only [Matrix.mul_assoc]
      _ = Z := by rw [hZZ, Matrix.one_mul, hLi, Matrix.one_mul, hAAi, Matrix.mul_one, hLL, Matrix.one_mul]
  have hPHinv : (P.conjTranspose)⁻¹ = L * A⁻¹ * L⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hPdef, Matrix.conjTranspose_conjTranspose]
    calc L * A⁻¹ * L⁻¹ * (L * A * L⁻¹) = L * (A⁻¹ * ((L⁻¹ * L) * A)) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLi, Matrix.one_mul, hAiA, Matrix.mul_one, hLL]
  have hrel : P' = Z⁻¹ * (P.conjTranspose)⁻¹ * Z := by rw [hPHinv]
  have hPl : IsLoUni (P.conjTranspose)⁻¹ := by rw [hPHinv]; exact hLAiL
  have hP'Hinv : (P'.conjTranspose)⁻¹ = P'inv.conjTranspose := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← Matrix.conjTranspose_mul, hQQ, Matrix.conjTranspose_one]
  have hP'inv_eq : P'⁻¹ = P'inv := Matrix.inv_eq_left_inv hQQ'
  have hP'l : IsLoUni (P'.conjTranspose)⁻¹ := by
    rw [hP'Hinv, ← hP'inv_eq]; exact lo_conjT (up_inv hP'u)
  have hZtZ : ((Z.conjTranspose)⁻¹) * Z.conjTranspose = 1 := nonsing_inv_mul _ hZtu
  have hrel' : P = (Z.conjTranspose)⁻¹ * (P'.conjTranspose)⁻¹ * Z.conjTranspose := by
    rw [hP'Hinv, hP'invdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have hZc : (Z⁻¹).conjTranspose * Z.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, hZZ, Matrix.conjTranspose_one]
    calc P = ((Z.conjTranspose)⁻¹ * Z.conjTranspose) * P * ((Z⁻¹).conjTranspose * Z.conjTranspose) := by
          rw [hZtZ, hZc, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hPdef]; simp only [Matrix.mul_assoc]

  have hUU1 : UU P P' * UU Pinv P'inv = 1 := by rw [UU_mul, hPP, hQQ, UU_one]
  have hUU2 : UU Pinv P'inv * UU P P' = 1 := by rw [UU_mul, hPP', hQQ', UU_one]
  set sg := sE (gg F0 F'.fl) hGr (UU P P') (UU Pinv P'inv) hUU1 hUU2 with hsg
  have hsi : ∀ x y, (VS D).hT (sg x) (sg y) = (VS D).hT x y :=
    sL_isom (gg F0 F'.fl) hGr (UU P P') (UU_isom F0 F'.fl hPu hP'u hZrel)

  have hLX0 : SI k1 (L * X0 * L⁻¹) := intE_matmul (intE_matmul hdL hX0) hdLi
  have hLX1 : SI k1 (L * X1 * L⁻¹) := intE_matmul (intE_matmul hdL hX1) hdLi
  have hZX0 : SI k2 (Z⁻¹ * (L * X0 * L⁻¹) * Z) := intE_matmul (intE_matmul hdZi hLX0) hdZ
  have hZX1 : SI k2 (Z⁻¹ * (L * X1 * L⁻¹) * Z) := intE_matmul (intE_matmul hdZi hLX1) hdZ
  have eP : P - 1 = (((q * k1 * k2 : ℕ) : D.host.E) • (L * X0 * L⁻¹)).conjTranspose := by
    rw [hPdef, ← Matrix.conjTranspose_one, ← Matrix.conjTranspose_sub]
    congr 1
    rw [← hLL, show L * A * L⁻¹ - L * L⁻¹ = L * (A - 1) * L⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one], hA1, Matrix.mul_smul, Matrix.smul_mul]
  have ePi : Pinv - 1 = (((q * k1 * k2 : ℕ) : D.host.E) • (L * X1 * L⁻¹)).conjTranspose := by
    rw [hPinvdef, ← Matrix.conjTranspose_one, ← Matrix.conjTranspose_sub]
    congr 1
    rw [← hLL, show L * A⁻¹ * L⁻¹ - L * L⁻¹ = L * (A⁻¹ - 1) * L⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one], hAi1, Matrix.mul_smul, Matrix.smul_mul]
  have eP' : P' - 1 = ((q * k2 * k1 : ℕ) : D.host.E) • (Z⁻¹ * (L * X1 * L⁻¹) * Z) := by
    rw [hP'def, conj_sub_one hZu, ← hLL, show L * A⁻¹ * L⁻¹ - L * L⁻¹ = L * (A⁻¹ - 1) * L⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one], hAi1, ← hN2, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have eP'i : P'inv - 1 = ((q * k2 * k1 : ℕ) : D.host.E) • (Z⁻¹ * (L * X0 * L⁻¹) * Z) := by
    rw [hP'invdef, conj_sub_one hZu, ← hLL, show L * A * L⁻¹ - L * L⁻¹ = L * (A - 1) * L⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one], hA1, ← hN2, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hXUU : ∀ m k, IntE ((UU P P' - 1) m k / ((mc * mg : ℕ) : D.host.E)) := by
    rw [UU_sub_one]
    rintro (i | i) (j | j)
    · simp only [Matrix.fromBlocks_apply₁₁]; rw [eP]; exact div_int_conj hLX0 hq0 i j
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_div]; exact intE_zero
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_div]; exact intE_zero
    · simp only [Matrix.fromBlocks_apply₂₂]; rw [eP']; exact div_int hZX1 hq0 i j
  have hXUU' : ∀ m k, IntE ((UU Pinv P'inv - 1) m k / ((mc * mg : ℕ) : D.host.E)) := by
    rw [UU_sub_one]
    rintro (i | i) (j | j)
    · simp only [Matrix.fromBlocks_apply₁₁]; rw [ePi]; exact div_int_conj hLX1 hq0 i j
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_div]; exact intE_zero
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_div]; exact intE_zero
    · simp only [Matrix.fromBlocks_apply₂₂]; rw [eP'i]; exact div_int hZX0 hq0 i j
  have hin := sL_lat (gg F0 F'.fl) t.lam (UU P P') hmc0 hmg0 hmc hmgL hXUU
  have hin' := sL_lat (gg F0 F'.fl) t.lam (UU Pinv P'inv) hmc0 hmg0 hmc hmgL hXUU'
  have hsΛ : Formalism.HermitianLatticesTheory.gmap sg t.lam = t.lam := by
    ext x
    rw [Formalism.L2.SG.Saturated.mem_gmap_iff]
    constructor
    · intro hx
      have := hin _ hx
      rwa [show sL (gg F0 F'.fl) (UU P P') (sg.symm x) = sg (sg.symm x) from rfl, LinearEquiv.apply_symm_apply] at this
    · intro hx; exact hin' x hx
  have hAut : IsAutLam (VS D) t.lam sg := ⟨hsi, hsΛ⟩

  have hN1 : sg ∈ NLam t.lam (lf D F0) := by
    refine ⟨hAut, fun j x hx => sL_Xa F0 F'.fl hGr hPu j x hx, fun x hx => ?_⟩
    have hx0 : ∀ a : Fin D.R.rS, (VS D).hT (F0.e a) x = 0 := fun a =>
      (Formalism.L2.SG.Pf.mem_orth' _ x).1 hx _ (Submodule.subset_span ⟨a, rfl⟩)
    exact sL_orth F0 F'.fl hGr hPu hZu hrel hPl x hx0
  have hN2' : sg ∈ NLam t.lam F' := by
    refine ⟨hAut, fun j x hx => sL_Xa' F0 F'.fl hGr hP'u j x hx, fun x hx => ?_⟩
    have hx0 : ∀ a : Fin D.R.rS, (VS D).hT (F'.fl.e a) x = 0 := fun a =>
      (Formalism.L2.SG.Pf.mem_orth' _ x).1 hx _ (Submodule.subset_span ⟨a, rfl⟩)
    exact sL_orth' F0 F'.fl hGr hP'u hZtu hrel' hP'l x hx0
  refine Subgroup.subset_closure ⟨sg, ⟨hN1, hN2'⟩, P, fun b => ?_, ?_⟩
  · exact sL_frame F0 F'.fl hGr P P' b
  · show A = L⁻¹ * P.conjTranspose * L
    rw [hPdef, Matrix.conjTranspose_conjTranspose]
    calc A = (L⁻¹ * L) * A * (L⁻¹ * L) := by rw [hLi, Matrix.one_mul, Matrix.mul_one]
      _ = L⁻¹ * (L * A * L⁻¹) * L := by simp only [Matrix.mul_assoc]
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
