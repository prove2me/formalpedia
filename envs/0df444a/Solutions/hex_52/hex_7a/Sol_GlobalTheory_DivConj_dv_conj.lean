-- Prove2me | solution 1 for GlobalTheory.DivConj.dv_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:27.731719+00:00
-- url     : https://prove2.me/submissions/03daf1c9-3136-4e50-a854-84ca5e396976

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemCompletedLatticeIffDualSplitPlace
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsConjPrimeEqDualLabel
import Theorems.hex_59.hex_84.Thm_GlobalTheory_DivConj_cT_mul
import Theorems.hex_66.hex_5f.Thm_GlobalTheory_DivConj_cT_smul
import Theorems.hex_86.hex_a0.Thm_GlobalTheory_DivConj_cT_cT
import Theorems.hex_32.hex_76.Thm_GlobalTheory_DivConj_cT_one
import Theorems.hex_09.hex_d6.Thm_GlobalTheory_DivConj_cT_diagonal
import Theorems.hex_e1.hex_b3.Thm_GlobalTheory_DivConj_comp_mulVec
import Theorems.hex_64.hex_a8.Thm_GlobalTheory_DivConj_smul_congr_left
import Theorems.hex_3f.hex_0a.Thm_GlobalTheory_DivConj_smul_congr_right
import Theorems.hex_30.hex_b2.Thm_GlobalTheory_DivConj_cT_congr
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_DivConj_ext_cols
import Theorems.hex_7b.hex_eb.Thm_GlobalTheory_DivConj_int_single
import Theorems.hex_2d.hex_4d.Thm_GlobalTheory_DivConj_cT_mulVec_apply
import Theorems.hex_dc.hex_9f.Thm_GlobalTheory_DivConj_dv_of_rel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_LatIntFacts_exists_left_inverse
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_26.hex_03.Thm_GlobalTheory_SplitStab_hform_eq
import Theorems.hex_d2.hex_c2.Thm_GlobalTheory_UnitaryDoubleCoset_cT_cT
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivConj
variable {A : Type} [CommRing A] {n : ℕ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.DivConj
theorem _root_.solution (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) {J Ji : Matrix (Fin n) (Fin n) A} (hJ : J * Ji = 1)
    (hJh : Formalism.UG.cT σ J = J) {I : AddSubgroup A} (hI : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I)
    (hIσ : ∀ x ∈ I, σ x ∈ I) (hI1 : (1 : A) ∈ I) {Λ : (Fin n → A) → Prop}
    (hL : ∀ y, Λ y ↔ ∀ z, Λ z → Formalism.UG.hform σ J z y ∈ I) {ε : A} (hε : ε * ε = ε) (hεI : ε ∈ I)
    {g g' : Matrix (Fin n) (Fin n) A} (hgg : g * g' = 1) (hg : Formalism.UG.cT σ g * J * g = J)
    {u v : Fin n → A} (huv : ∀ i, u i * v i = 1)
    (hC : ∀ B : Matrix (Fin n) (Fin n) A, (∀ y, Λ y → ∃ z : Fin n → A, (∀ i, z i ∈ I) ∧ ε • y = ε • B *ᵥ z) →
      ∃ C : Matrix (Fin n) (Fin n) A, ε • (B * C) = ε • 1 ∧ ε • (C * B) = ε • 1)
    (h : GlobalTheory.DivDual.Dv Λ (· ∈ I) ε u g) : GlobalTheory.DivDual.Dv Λ (· ∈ I) (σ ε) (fun i => σ (v i)) g := by
  obtain ⟨B, b1, b2, b3, b4⟩ := h
  obtain ⟨C, hBC, hCB⟩ := hC B b2
  have hJi : Ji * J = 1 := mul_eq_one_comm.1 hJ
  have hσε : σ ε * σ ε = σ ε := by rw [← map_mul, hε]

  have ez : ∀ j, ∃ z : Fin n → A, (∀ i, z i ∈ I) ∧
      ε • g *ᵥ (ε • B *ᵥ Pi.single j 1) = ε • B *ᵥ (fun i => u i * z i) :=
    fun j => b3 _ (b1 _ (int_single hI1 j))
  choose zc hzc ezc using ez
  have hZ : ε • (g * B) = ε • (B * Matrix.diagonal u * Matrix.of fun i j => zc j i) := by
    refine ext_cols fun j => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have e1 : (Matrix.of fun i j => zc j i) *ᵥ Pi.single j 1 = zc j := by
      funext i; simp [Matrix.mulVec_single_one]
    have e2 := ezc j
    rw [Matrix.mulVec_smul, smul_smul, hε] at e2
    rw [e2, e1]
    congr 2
    funext i; simp [Matrix.mulVec_diagonal]

  have ez' : ∀ j, ∃ w : Fin n → A, (∀ i, w i ∈ I) ∧
      ε • g *ᵥ (B *ᵥ w) = ε • B *ᵥ (fun i => u i * (Pi.single j (1 : A) : Fin n → A) i) := by
    intro j
    obtain ⟨y, hy, e⟩ := b4 _ (int_single hI1 j)
    obtain ⟨w, hw, e'⟩ := b2 y hy
    refine ⟨w, hw, ?_⟩
    have e3 : ε • g *ᵥ (ε • B *ᵥ w) = ε • g *ᵥ (B *ᵥ w) := by
      rw [Matrix.mulVec_smul, smul_smul, hε]
    rw [← e3, ← e', Matrix.mulVec_smul, smul_smul, hε, e]
  choose wc hwc ewc using ez'
  have hZ' : ε • (g * B * Matrix.of fun i j => wc j i) = ε • (B * Matrix.diagonal u) := by
    refine ext_cols fun j => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have e1 : (Matrix.of fun i j => wc j i) *ᵥ Pi.single j 1 = wc j := by
      funext i; simp [Matrix.mulVec_single_one]
    rw [e1, ewc j]
    congr 2
    funext i; simp [Matrix.mulVec_diagonal]
  set Z : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => zc j i with hZdef
  set Z' : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => wc j i with hZ'def
  have cancel : ∀ X, ε • (Matrix.diagonal v * C * (B * Matrix.diagonal u * X)) = ε • X := by
    intro X
    have e : Matrix.diagonal v * C * (B * Matrix.diagonal u * X) =
        Matrix.diagonal v * ((C * B) * (Matrix.diagonal u * X)) := by simp only [Matrix.mul_assoc]
    rw [e, smul_congr_left _ (smul_congr_right _ hCB), Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    have : (fun i => v i * u i) = fun _ => (1 : A) := funext fun i => by rw [mul_comm]; exact huv i
    rw [this, Matrix.diagonal_one, Matrix.one_mul]
  have hZZ' : ε • (Z * Z') = ε • 1 := by
    have a : ε • (B * Matrix.diagonal u * (Z * Z')) = ε • (B * Matrix.diagonal u * 1) := by
      rw [← Matrix.mul_assoc, smul_congr_right Z' hZ.symm, Matrix.mul_one]
      exact hZ'
    rw [← cancel (Z * Z'), ← cancel 1]
    exact smul_congr_left _ a
  have hZ'Z : ε • (Z' * Z) = ε • 1 := GlobalTheory.LatIntFacts.exists_left_inverse ε Z Z' hε hZZ'

  have hMN : ε • (J * g * B * (C * g' * Ji)) = ε • 1 := by
    have e : J * g * B * (C * g' * Ji) = J * g * ((B * C) * (g' * Ji)) := by simp only [Matrix.mul_assoc]
    rw [e, smul_congr_left (J * g) (smul_congr_right (g' * Ji) hBC), Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc g, hgg, Matrix.one_mul, hJ]
  have hL1 : ε • (C * Ji * Formalism.UG.cT σ g * (J * g * B)) = ε • 1 := by
    have e : C * Ji * Formalism.UG.cT σ g * (J * g * B) = C * (Ji * (Formalism.UG.cT σ g * J * g) * B) := by
      simp only [Matrix.mul_assoc]
    rw [e, hg, hJi, Matrix.one_mul]
    exact hCB
  have hR1 : ε • (Z' * Matrix.diagonal v * (C * Ji) * (J * g * B)) = ε • 1 := by
    have e : Z' * Matrix.diagonal v * (C * Ji) * (J * g * B) = Z' * Matrix.diagonal v * C * (g * B) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ji J, hJi, Matrix.one_mul]
    rw [e, smul_congr_left _ hZ]
    calc ε • (Z' * Matrix.diagonal v * C * (B * Matrix.diagonal u * Z))
        = ε • (Z' * (Matrix.diagonal v * C * (B * Matrix.diagonal u * Z))) := by simp only [Matrix.mul_assoc]
      _ = ε • (Z' * Z) := smul_congr_left Z' (cancel Z)
      _ = ε • 1 := hZ'Z
  have hkey : ε • (C * Ji * Formalism.UG.cT σ g) = ε • (Z' * Matrix.diagonal v * (C * Ji)) := by
    calc ε • (C * Ji * Formalism.UG.cT σ g) = ε • (C * Ji * Formalism.UG.cT σ g * ((J * g * B) * (C * g' * Ji))) := by
          rw [smul_congr_left _ hMN, Matrix.mul_one]
      _ = ε • (1 * (C * g' * Ji)) := by rw [← Matrix.mul_assoc]; exact smul_congr_right _ hL1
      _ = ε • (Z' * Matrix.diagonal v * (C * Ji) * (J * g * B) * (C * g' * Ji)) := (smul_congr_right _ hR1).symm
      _ = ε • (Z' * Matrix.diagonal v * (C * Ji)) := by
          rw [Matrix.mul_assoc _ (J * g * B), smul_congr_left _ hMN, Matrix.mul_one]

  have hrel : σ ε • (g * Formalism.UG.cT σ (C * Ji)) =
      σ ε • (Formalism.UG.cT σ (C * Ji) * Matrix.diagonal (fun i => σ (v i)) * Formalism.UG.cT σ Z') := by
    have := cT_congr σ hkey
    rw [cT_mul σ (C * Ji) (Formalism.UG.cT σ g), cT_cT σ hσ, cT_mul σ (Z' * Matrix.diagonal v) (C * Ji),
      cT_mul σ Z' (Matrix.diagonal v), cT_diagonal] at this
    rw [this, Matrix.mul_assoc]
  have hWW : σ ε • (Formalism.UG.cT σ Z' * Formalism.UG.cT σ Z) = σ ε • 1 := by
    rw [← cT_mul, ← cT_one σ]
    exact cT_congr σ hZZ'
  have hJi' : Formalism.UG.cT σ Ji = Ji := by
    have h0 : Formalism.UG.cT σ Ji * J = 1 := by
      conv_lhs => rw [← hJh]
      rw [← cT_mul, hJ, cT_one]
    calc Formalism.UG.cT σ Ji = Formalism.UG.cT σ Ji * (J * Ji) := by rw [hJ, Matrix.mul_one]
      _ = Ji := by rw [← Matrix.mul_assoc, h0, Matrix.one_mul]
  have intT : ∀ {M : Matrix (Fin n) (Fin n) A}, (∀ i j, M i j ∈ I) → ∀ i j, Formalism.UG.cT σ M i j ∈ I :=
    fun hM i j => hIσ _ (hM j i)
  refine dv_of_rel hI hσε (fun z hz => ?_) (fun y hy => ?_) (intT fun i j => hwc j i) (intT fun i j => hzc j i)
    hrel hWW
  · refine (hL _).2 fun w hw => ?_
    obtain ⟨z'', hz'', e⟩ := b2 w hw
    have hB' : Formalism.UG.cT σ (ε • B) * J * Formalism.UG.cT σ (C * Ji) = σ ε • 1 := by
      rw [cT_mul σ C Ji, hJi', ← Matrix.mul_assoc, Matrix.mul_assoc (Formalism.UG.cT σ (ε • B)) J Ji, hJ, Matrix.mul_one,
        ← cT_mul, Matrix.mul_smul, hCB, cT_smul, cT_one]
    have e3 : Formalism.UG.hform σ J w (σ ε • Formalism.UG.cT σ (C * Ji) *ᵥ z) =
        (fun i => σ ((ε • w) i)) ⬝ᵥ (J *ᵥ (Formalism.UG.cT σ (C * Ji) *ᵥ z)) := by
      rw [GlobalTheory.SplitStab.hform_eq, Matrix.mulVec_smul, dotProduct_smul]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
    rw [e3, e, ← Matrix.smul_mulVec, comp_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [hB', Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    exact sum_mem fun i _ => hI _ (hIσ _ (hz'' i)) _ (hI _ (hIσ _ hεI) _ (hz i))
  · refine ⟨Formalism.UG.cT σ (ε • B) *ᵥ (J *ᵥ y), fun j => ?_, ?_⟩
    · have h0 := (hL y).1 hy _ (b1 _ (int_single hI1 j))
      rw [cT_mulVec_apply, Matrix.smul_mulVec]; exact h0
    · have hXB : Formalism.UG.cT σ (C * Ji) * Formalism.UG.cT σ (ε • B) * J = σ ε • 1 := by
        rw [← cT_mul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.smul_mul, hBC, Matrix.smul_mul, Matrix.one_mul,
          cT_smul, hJi', Matrix.smul_mul, hJi]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [hXB, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hσε]
end GlobalTheory.DivConj
