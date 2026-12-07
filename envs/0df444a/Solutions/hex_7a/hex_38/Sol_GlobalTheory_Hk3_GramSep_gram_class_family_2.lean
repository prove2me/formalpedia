-- Prove2me | solution 2 for GlobalTheory.Hk3.GramSep.gram_class_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:42.491205+00:00
-- url     : https://prove2.me/submissions/180c64c8-f791-4df7-bd73-b55a12b4259f

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_6e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteRepresentativesModUniformizerPowStatement
import Definitions.hex_43.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetRepresentativesMulInvIntegralStatement
import Definitions.hex_26.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteSkewHermitianValuationMaxQuotSumStatement
import Definitions.hex_81.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmithNormalFormGeneratorsExactOrdersStatement
import Definitions.hex_2b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGramCorrectionSkewHermitianMaximalStatement
import Definitions.hex_09.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OneAddMaximalMatrixIntegralInverseStatement
import Definitions.hex_87.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOneAddSkewHermitianMulLatticeStatement
import Definitions.hex_6a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VacuumPhaseSubTraceMemIntegersStatement
import Definitions.hex_88.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralOfTraceCharPairingSkewHermitianStatement
import Definitions.hex_b2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramDifferenceEntryMemUniformizerPowIntegersStatement
import Definitions.hex_60.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassEqOfSigmaHermitianFormBoundsStatement
import Definitions.hex_06.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceSkewHermitianGramIntegralStatement
import Definitions.hex_f8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramHermitianSkewTraceSigmaFixedStatement
import Definitions.hex_3e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SkewConjGramSigmaConjTransposeTraceIdentityStatement
import Definitions.hex_49.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGramClassRepsSelfDualLatticeGroup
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
import Theorems.hex_54.hex_0c.Thm_GlobalTheory_Hk3_Inh_v_two
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_Hk3_Smith_blk_succ_succ
import Theorems.hex_ee.hex_ba.Thm_GlobalTheory_Hk3_Smith_blk_succ_zero
import Theorems.hex_93.hex_db.Thm_GlobalTheory_Hk3_Smith_blk_zero_succ
import Theorems.hex_cb.hex_0c.Thm_GlobalTheory_Hk3_Smith_blk_zero_zero
import Theorems.hex_30.hex_61.Thm_GlobalTheory_Hk3_glint_entry
import Theorems.hex_e0.hex_09.Thm_GlobalTheory_Hk3_matMul_int
import Theorems.hex_0b.hex_ae.Thm_GlobalTheory_T_exists_finite_representatives_mod_uniformizerPow
import Theorems.hex_f0.hex_c0.Thm_GlobalTheory_T_exists_finset_representatives_mul_inv_integral
import Theorems.hex_d1.hex_c8.Thm_GlobalTheory_T_exists_smithNormalForm_generators_exactOrders
import Theorems.hex_28.hex_f7.Thm_GlobalTheory_T_finite_skewHermitian_valuationMax_quot_sum
import Theorems.hex_8f.hex_1c.Thm_GlobalTheory_T_gramClassEq_of_sigmaHermitianForm_bounds
import Theorems.hex_7b.hex_d0.Thm_GlobalTheory_T_gramDifference_entry_mem_uniformizerPow_integers
import Theorems.hex_c0.hex_37.Thm_GlobalTheory_T_gram_hermitian_skewTrace_sigmaFixed
import Theorems.hex_84.hex_79.Thm_GlobalTheory_T_integral_gramCorrection_skewHermitian_maximal
import Theorems.hex_f7.hex_7e.Thm_GlobalTheory_T_integral_of_traceCharPairing_skewHermitian
import Theorems.hex_25.hex_14.Thm_GlobalTheory_T_one_add_maximal_matrix_integral_inverse
import Theorems.hex_77.hex_64.Thm_GlobalTheory_T_selfDual_one_add_skewHermitian_mul_lattice
import Theorems.hex_65.hex_f2.Thm_GlobalTheory_T_skewConjGram_sigmaConjTranspose_trace_identity
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_T_trace_skewHermitian_gram_integral_alt
import Theorems.hex_f6.hex_15.Thm_GlobalTheory_T_vacuumPhase_sub_trace_mem_integers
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
attribute [local simp] GlobalTheory.Hk3.Smith.blk_succ_succ
attribute [local simp] GlobalTheory.Hk3.Smith.blk_succ_zero
attribute [local simp] GlobalTheory.Hk3.Smith.blk_zero_succ
attribute [local simp] GlobalTheory.Hk3.Smith.blk_zero_zero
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
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.GramSep
open GlobalTheory.Hk3
namespace GlobalTheory.Hk3.GramSep
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q : ℕ) (δ : L)
    (n n' : ℕ) (JS : GL (Fin n) L) (JT : GL (Fin n') L) (ψ : AddChar L ℂ),
    Formalism.UG.IsUnramInv ϖ σ q → Odd q → JS ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) → JT ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) →
    (∀ i j, σ ((JS : Matrix (Fin n) (Fin n) L) i j) = (JS : Matrix (Fin n) (Fin n) L) j i) →
    (∀ i j, σ ((JT : Matrix (Fin n') (Fin n') L) i j) = (JT : Matrix (Fin n') (Fin n') L) j i) →
    (Valued.v δ = 1 ∧ σ δ = -δ) → (∀ a ∈ Formalism.UG.intL L, σ a = a → ψ a = 1) →
    (∃ a ∈ Formalism.UG.intL L, σ a = a ∧ ψ (ϖ⁻¹ * a) ≠ 1) →
    ∀ x : Matrix (Fin n') (Fin n) L, (∀ i j, (x * ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * Matrix.transpose (x.map σ)) i j ∈ Formalism.UG.intL L) →
    ∀ a : GL (Fin n) L, GlobalTheory.Hk3.HoweG.SelfDual σ JS a ∧
      (∀ y : Matrix (Fin n') (Fin n) L, GlobalTheory.Hk3.HoweG.HomA σ JS JT x y ↔
        ∀ i j, (y * (a : Matrix (Fin n) (Fin n) L)) i j ∈ Formalism.UG.intL L) ∧
      (∀ v : Fin n → L, (∀ i, v i ∈ Formalism.UG.intL L) →
        ((∃ u : Fin n → L, (∀ i, u i ∈ Formalism.UG.intL L) ∧ v = (a : Matrix (Fin n) (Fin n) L) *ᵥ u) ↔
          ∀ i, (x *ᵥ v) i ∈ Formalism.UG.intL L)) ∧
      (∀ w : Fin n → L, (∃ u v : Fin n → L, (∀ i, u i ∈ Formalism.UG.intL L) ∧ (∀ i, v i ∈ Formalism.UG.intL L) ∧
          w = (a : Matrix (Fin n) (Fin n) L) *ᵥ u + v) ↔
        ∃ v : Fin n → L, ∃ w' : Fin n' → L, (∀ i, v i ∈ Formalism.UG.intL L) ∧ (∀ i, w' i ∈ Formalism.UG.intL L) ∧
          w = v + GlobalTheory.Hk3.HoweG.adj σ JS JT x *ᵥ w') →
    ∃ Y : Finset (Matrix (Fin n') (Fin n) L), x ∈ Y ∧ (∀ y ∈ Y, GlobalTheory.Hk3.HoweG.HomA σ JS JT x y) ∧
      (∀ y ∈ Y, ∀ y' ∈ Y, y - y' ∈ GlobalTheory.Hk3.HoweDuality.intMat L n' n → y = y') ∧
      ∃ (B : Type) (_ : AddCommGroup B) (_ : Fintype B) (b0 : B → GL (Fin n) L)
        (l : B → Matrix (Fin n') (Fin n) L → Matrix (Fin n') (Fin n) L),
        (∀ b, GlobalTheory.Hk3.HoweG.SelfDual σ JS (b0 b)) ∧
        (∀ b, ∀ y ∈ Y, l b y ∈ GlobalTheory.Hk3.HoweDuality.intMat L n' n ∧
          ∃ u : Matrix (Fin n') (Fin n) L, (∀ i j, u i j ∈ Formalism.UG.intL L) ∧
            y + l b y = u * (((b0 b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)) ∧
        (∀ b, ∀ u : Matrix (Fin n') (Fin n) L, (∀ i j, u i j ∈ Formalism.UG.intL L) →
          ∃ y ∈ Y, u * (((b0 b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - (y + l b y) ∈ GlobalTheory.Hk3.HoweDuality.intMat L n' n) ∧
        (∀ b b', ∀ y ∈ Y, ψ (-((GlobalTheory.Hk3.locH σ δ JS JT y (l (b + b') y) + σ (GlobalTheory.Hk3.locH σ δ JS JT y (l (b + b') y))) / 2)) = ψ (-((GlobalTheory.Hk3.locH σ δ JS JT y (l b y) + σ (GlobalTheory.Hk3.locH σ δ JS JT y (l b y))) / 2)) * ψ (-((GlobalTheory.Hk3.locH σ δ JS JT y (l b' y) + σ (GlobalTheory.Hk3.locH σ δ JS JT y (l b' y))) / 2))) ∧
        (∀ y ∈ Y, GlobalTheory.Hk3.HoweG.GramEq σ JT x y ↔ ∀ b, ψ (-((GlobalTheory.Hk3.locH σ δ JS JT y (l b y) + σ (GlobalTheory.Hk3.locH σ δ JS JT y (l b y))) / 2)) = ψ (-((GlobalTheory.Hk3.locH σ δ JS JT x (l b x) + σ (GlobalTheory.Hk3.locH σ δ JS JT x (l b x))) / 2))) := by
  intro L _ _ ϖ σ q δ n n' JS JT ψ hU hodd hSint hTint hS hT hδ hpsi_int hpsi_ne x hx a ha
  obtain ⟨hSD, hHom, hN, hNv⟩ := ha
  classical
  have hσσ : ∀ z, σ (σ z) = z := hU.1
  have hσv : ∀ z, Valued.v (σ z) = Valued.v z := hU.2.1
  have hvϖ := hU.2.2.2.1
  have hϖO : ϖ ∈ Formalism.UG.intL L := by
    show Valued.v ϖ ≤ 1
    rw [hvϖ]
    exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by norm_num))
  have h2 : Valued.v (2 : L) = 1 := GlobalTheory.Hk3.Inh.v_two hU hodd
  have hδO : δ ∈ Formalism.UG.intL L := by show Valued.v δ ≤ 1; rw [hδ.1]
  have hSJ : ∀ i j, (JS : Matrix (Fin n) (Fin n) L) i j ∈ Formalism.UG.intL L := fun i j => glint_entry hSint i j
  have hSJi : ∀ i j, ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j ∈ Formalism.UG.intL L :=
    fun i j => glint_entry (Subgroup.inv_mem _ hSint) i j
  have hTJ : ∀ i j, (JT : Matrix (Fin n') (Fin n') L) i j ∈ Formalism.UG.intL L := fun i j => glint_entry hTint i j
  have hmv : ∀ {p s : ℕ} (A : Matrix (Fin p) (Fin s) L) (v : Fin s → L), (∀ i j, A i j ∈ Formalism.UG.intL L) →
      (∀ i, v i ∈ Formalism.UG.intL L) → ∀ i, (A *ᵥ v) i ∈ Formalism.UG.intL L := by
    intro p s A v hA hv i
    simp only [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hA i j) (hv j)

  have hxx : HoweG.HomA σ JS JT x x := by
    refine ⟨fun u _ hxu => hxu, fun w hw i => ?_⟩
    rw [Matrix.mulVec_mulVec]
    refine hmv _ w (fun k l => ?_) hw i
    have e1 : x * HoweG.adj σ JS JT x = (x * ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * Matrix.transpose (x.map σ)) *
        (JT : Matrix (Fin n') (Fin n') L) := by
      simp only [HoweG.adj, Formalism.UG.cT, Matrix.mul_assoc]
    rw [e1]
    exact matMul_int hx hTJ k l
  have hxa : ∀ i j, (x * (a : Matrix (Fin n) (Fin n) L)) i j ∈ Formalism.UG.intL L := (hHom x).mp hxx

  obtain ⟨r, M, e, he1, hMint, hD1, hD2, hD3⟩ := GlobalTheory.T.exists_smithNormalForm_generators_exactOrders L ϖ hvϖ n a
  have hR := GlobalTheory.T.exists_finite_representatives_mod_uniformizerPow L ϖ σ q hU
  obtain ⟨Y, hxY, hYa, hYd, hYc⟩ := GlobalTheory.T.exists_finset_representatives_mul_inv_integral L ϖ hvϖ hR n n' a x hxa
  haveI hfin := GlobalTheory.T.finite_skewHermitian_valuationMax_quot_sum L ϖ σ hvϖ hR r e
  set G := gam σ ϖ e with hG
  set G0 := (gam0 σ ϖ e).addSubgroupOf G with hG0
  let Γf : (G ⧸ G0) → Matrix (Fin r) (Fin r) L := fun b => ((Quotient.out b : G) : Matrix (Fin r) (Fin r) L)
  have hΓ : ∀ b, Γf b ∈ gam σ ϖ e := fun b => (Quotient.out b).2
  let E : (G ⧸ G0) → Matrix (Fin n) (Fin n) L := fun b => M * Γf b * Formalism.UG.cT σ M * (JS : Matrix (Fin n) (Fin n) L)
  have hEi : ∀ b, _ := fun b => GlobalTheory.T.integral_gramCorrection_skewHermitian_maximal L ϖ σ hvϖ hσv n r JS a M e (Γf b) hSJ hSD he1 hMint hD1 (hΓ b)
  have hsk : ∀ b, _ := fun b => GlobalTheory.T.skewConjGram_sigmaConjTranspose_trace_identity L σ hσσ n r JS M (Γf b) hS (hΓ b).1
  choose kf hkf hkinv using fun b => GlobalTheory.T.one_add_maximal_matrix_integral_inverse L n (E b) (hEi b).2.2
  have hEint : ∀ b i j, E b i j ∈ Formalism.UG.intL L := fun b i j => le_of_lt ((hEi b).2.2 i j)

  have hEa : ∀ b, ∀ z : Matrix (Fin n') (Fin n) L, (∀ i j, (z * (a : Matrix (Fin n) (Fin n) L)) i j ∈ Formalism.UG.intL L) →
      ∀ i j, (z * E b) i j ∈ Formalism.UG.intL L := by
    intro b z hz i j
    have e1 : z * E b = (z * (a : Matrix (Fin n) (Fin n) L)) * (((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * E b) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a : Matrix (Fin n) (Fin n) L), Units.mul_inv, Matrix.one_mul]
    rw [e1]; exact matMul_int hz (hEi b).1 i j
  have hkk : ∀ b, (((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - 1 =
      -(E b * (((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)) := by
    intro b
    have h1 := Units.mul_inv (kf b)
    rw [hkf b, Matrix.add_mul, Matrix.one_mul] at h1
    calc (((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - 1
        = ((((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) + E b * (((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)) - 1 -
            E b * (((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := by abel
      _ = _ := by rw [h1]; abel
  let b0 : (G ⧸ G0) → GL (Fin n) L := fun b => kf b * a
  let l : (G ⧸ G0) → Matrix (Fin n') (Fin n) L → Matrix (Fin n') (Fin n) L :=
    fun b y => y * ((((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - 1)
  have hb0inv : ∀ b, (((b0 b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      ((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * (((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := by
    intro b; simp only [b0, _root_.mul_inv_rev, Units.val_mul]
  have hlint : ∀ b, ∀ z : Matrix (Fin n') (Fin n) L, (∀ i j, (z * (a : Matrix (Fin n) (Fin n) L)) i j ∈ Formalism.UG.intL L) →
      z * ((((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - 1) ∈ HoweDuality.intMat L n' n := by
    intro b z hz i j
    rw [hkk b, Matrix.mul_neg, ← Matrix.mul_assoc]
    exact (Formalism.UG.intL L).neg_mem (matMul_int (hEa b z hz) (hkinv b) i j)

  let Φ : Matrix (Fin n') (Fin n) L → Matrix (Fin r) (Fin r) L :=
    fun y => Formalism.UG.cT σ (y * M) * (JT : Matrix (Fin n') (Fin n') L) * (y * M)
  let w : (G ⧸ G0) → Matrix (Fin n') (Fin n) L → L := fun b y => δ * Matrix.trace (Γf b * Φ y)
  have hPA : ∀ T w0 : L, T - w0 ∈ Formalism.UG.intL L → σ w0 = w0 → ψ (-((T + σ T) / 2)) = ψ (-w0) := by
    intro T w0 hT0 hw0
    obtain ⟨o, hoO, rfl⟩ : ∃ o, o ∈ Formalism.UG.intL L ∧ T = w0 + o := ⟨T - w0, hT0, by ring⟩
    have hp : (o + σ o) / 2 ∈ Formalism.UG.intL L := by
      show Valued.v ((o + σ o) / 2) ≤ 1
      rw [map_div₀, h2, div_one]
      exact (Valuation.map_add _ _ _).trans (max_le hoO (by show Valued.v (σ o) ≤ 1; rw [hσv]; exact hoO))
    have hpσ : σ (-((o + σ o) / 2)) = -((o + σ o) / 2) := by
      rw [map_neg, map_div₀, map_add, hσσ, map_ofNat]; ring
    have e1 : -(((w0 + o) + σ (w0 + o)) / 2) = -w0 + -((o + σ o) / 2) := by
      have h2ne : (2 : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h2; exact zero_ne_one h2
      rw [map_add, hw0]; field_simp; ring
    rw [e1, AddChar.map_add_eq_mul, hpsi_int _ ((Formalism.UG.intL L).neg_mem hp) hpσ, mul_one]
  have hkey : ∀ b y, (∀ i j, (y * (a : Matrix (Fin n) (Fin n) L)) i j ∈ Formalism.UG.intL L) →
      ψ (-((locH σ δ JS JT y (l b y) + σ (locH σ δ JS JT y (l b y))) / 2)) = ψ (-(w b y)) := by
    intro b y hya
    apply hPA
    · have h1 := GlobalTheory.T.vacuumPhase_sub_trace_mem_integers L σ δ hσv hδO n n' JS a (kf b) JT (E b) y hSJ hSJi hTJ hSD (hsk b).1 (hEi b).1 (hEi b).2.1
        (hkf b) (hkinv b) hya
      rw [(hsk b).2 n' JT y] at h1
      exact h1
    · exact (GlobalTheory.T.gram_hermitian_skewTrace_sigmaFixed L σ δ hσσ hδ.2 n' r JT (y * M) (Γf b) hT (hΓ b).1).2
  have hw0 : ∀ Γ0 ∈ gam0 σ ϖ e, ∀ y, (∀ i j, (y * (a : Matrix (Fin n) (Fin n) L)) i j ∈ Formalism.UG.intL L) →
      δ * Matrix.trace (Γ0 * Φ y) ∈ Formalism.UG.intL L ∧ σ (δ * Matrix.trace (Γ0 * Φ y)) = δ * Matrix.trace (Γ0 * Φ y) :=
    fun Γ0 hΓ0 y hya => ⟨GlobalTheory.T.trace_skewHermitian_gram_integral_alt L ϖ σ δ hσv hδO n n' r JT a y M e Γ0 hTJ hya hD1 hΓ0,
      (GlobalTheory.T.gram_hermitian_skewTrace_sigmaFixed L σ δ hσσ hδ.2 n' r JT (y * M) Γ0 hT hΓ0.1).2⟩
  have hψ1 : ∀ s : L, s ∈ Formalism.UG.intL L → σ s = s → ψ s = 1 ∧ ψ (-s) = 1 := fun s hs hσs =>
    ⟨hpsi_int s hs hσs, hpsi_int _ ((Formalism.UG.intL L).neg_mem hs) (by rw [map_neg, hσs])⟩
  have hsplit : ∀ b b', ∃ Γ0 ∈ gam0 σ ϖ e, Γf (b + b') = Γ0 + Γf b + Γf b' := by
    intro b b'
    have h1 : (QuotientAddGroup.mk (Quotient.out b + Quotient.out b') : G ⧸ G0) = QuotientAddGroup.mk (Quotient.out (b + b')) := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
    have h3 := QuotientAddGroup.eq.mp h1
    refine ⟨((-(Quotient.out b + Quotient.out b') + Quotient.out (b + b') : G) : Matrix (Fin r) (Fin r) L),
      (AddSubgroup.mem_addSubgroupOf).mp h3, ?_⟩
    simp only [Γf, AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel

  have hψne : ∀ z : L, ψ z ≠ 0 := fun z h0 => by
    have := AddChar.map_add_eq_mul ψ z (-z)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨Y, hxY, fun y hy => (hHom y).mpr (hYa y hy), hYd, G ⧸ G0, inferInstance, Fintype.ofFinite _, b0, l,
    fun b => GlobalTheory.T.selfDual_one_add_skewHermitian_mul_lattice L σ hσv n JS a (kf b) (E b) hSJ hSD (hsk b).1 (hEint b) (hEi b).2.1 (hkf b) (hkinv b),
    fun b y hy => ⟨hlint b y (hYa y hy), y * (a : Matrix (Fin n) (Fin n) L), hYa y hy, ?_⟩,
    fun b u hu => ?_, fun b b' y hy => ?_, fun y hy => ?_⟩
  ·
    rw [hb0inv b, Matrix.mul_assoc, ← Matrix.mul_assoc (a : Matrix (Fin n) (Fin n) L), Units.mul_inv, Matrix.one_mul]
    simp only [l, Matrix.mul_sub, Matrix.mul_one]; abel
  ·
    obtain ⟨y, hy, hz⟩ := hYc u hu
    refine ⟨y, hy, ?_⟩
    set z := u * ((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - y with hzdef
    have hza : ∀ i j, (z * (a : Matrix (Fin n) (Fin n) L)) i j ∈ Formalism.UG.intL L := by
      intro i j
      have e1 : z * (a : Matrix (Fin n) (Fin n) L) = u - y * (a : Matrix (Fin n) (Fin n) L) := by
        rw [hzdef, Matrix.sub_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rw [e1]; exact (Formalism.UG.intL L).sub_mem (hu i j) (hYa y hy i j)
    have e2 : u * (((b0 b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - (y + l b y) =
        z + z * ((((kf b)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) - 1) := by
      rw [hb0inv b, hzdef]
      simp only [l, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [e2]
    exact (HoweDuality.intMat L n' n).add_mem hz (hlint b z hza)
  ·
    have hya := hYa y hy
    rw [hkey _ _ hya, hkey _ _ hya, hkey _ _ hya]
    obtain ⟨Γ0, hΓ0, hsum⟩ := hsplit b b'
    have e1 : -(w (b + b') y) = -(δ * Matrix.trace (Γ0 * Φ y)) + (-(w b y) + -(w b' y)) := by
      simp only [w, hsum, Matrix.add_mul, Matrix.trace_add]; ring
    obtain ⟨h0i, h0f⟩ := hw0 Γ0 hΓ0 y hya
    rw [e1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, (hψ1 _ h0i h0f).2, one_mul]
  ·
    have hya := hYa y hy
    have hΔh : ∀ j k, σ ((Φ y - Φ x) j k) = (Φ y - Φ x) k j := by
      intro j k
      simp only [Matrix.sub_apply, map_sub]
      rw [(GlobalTheory.T.gram_hermitian_skewTrace_sigmaFixed L σ δ hσσ hδ.2 n' r JT (y * M) 0 hT (fun _ _ => by simp)).1 j k,
        (GlobalTheory.T.gram_hermitian_skewTrace_sigmaFixed L σ δ hσσ hδ.2 n' r JT (x * M) 0 hT (fun _ _ => by simp)).1 j k]
    have hwd : ∀ b, w b y - w b x = δ * Matrix.trace (Γf b * (Φ y - Φ x)) := by
      intro b; simp only [w, Matrix.mul_sub, Matrix.trace_sub]; ring
    have hfix : ∀ b, σ (δ * Matrix.trace (Γf b * (Φ y - Φ x))) = δ * Matrix.trace (Γf b * (Φ y - Φ x)) := by
      intro b
      rw [← hwd, map_sub, (GlobalTheory.T.gram_hermitian_skewTrace_sigmaFixed L σ δ hσσ hδ.2 n' r JT (y * M) (Γf b) hT (hΓ b).1).2,
        (GlobalTheory.T.gram_hermitian_skewTrace_sigmaFixed L σ δ hσσ hδ.2 n' r JT (x * M) (Γf b) hT (hΓ b).1).2]
    constructor
    · intro hg b
      rw [hkey _ _ hya, hkey _ _ hxa]
      have hb := GlobalTheory.T.gramDifference_entry_mem_uniformizerPow_integers L ϖ σ n n' r JT a x y M e hϖO hN hMint hD1 hg
      have hint : δ * Matrix.trace (Γf b * (Φ y - Φ x)) ∈ Formalism.UG.intL L := by
        refine Subring.mul_mem _ hδO ?_
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Subring.sum_mem _ fun k _ => Subring.sum_mem _ fun j _ => ?_
        show Valued.v (Γf b k j * (Φ y - Φ x) j k) ≤ 1
        calc Valued.v (Γf b k j * (Φ y - Φ x) j k) = Valued.v (Γf b k j) * Valued.v ((Φ y - Φ x) j k) := map_mul _ _ _
          _ ≤ Valued.v ϖ ^ max (e k) (e j) * Valued.v ((Φ y - Φ x) j k) := mul_le_mul_of_nonneg_right ((hΓ b).2 k j) zero_le'
          _ = Valued.v ((Φ y - Φ x) j k * ϖ ^ max (e j) (e k)) := by rw [map_mul, map_pow, max_comm, mul_comm]
          _ ≤ 1 := hb j k
      have e1 : -(w b y) = -(w b x) + -(w b y - w b x) := by ring
      rw [e1, AddChar.map_add_eq_mul, hwd, (hψ1 _ hint (hfix b)).2, mul_one]
    · intro hb
      have hb' : ∀ b, ψ (-(w b y)) = ψ (-(w b x)) := fun b => (hkey b y hya).symm.trans ((hb b).trans (hkey b x hxa))
      refine GlobalTheory.T.gramClassEq_of_sigmaHermitianForm_bounds L ϖ σ hσσ hσv hϖO n n' r JT a x y M e hTJ hT hN hxa hya hMint hD1 hD2 hD3
        (GlobalTheory.T.integral_of_traceCharPairing_skewHermitian L ϖ σ q δ ψ hU hδ hpsi_ne r e _ hΔh ?_)
      intro Γ hΓm
      let bb : G ⧸ G0 := QuotientAddGroup.mk (⟨Γ, hΓm⟩ : G)
      have hq : -(⟨Γ, hΓm⟩ : G) + Quotient.out bb ∈ G0 :=
        QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' bb).symm
      have hΓ0 : -Γ + Γf bb ∈ gam0 σ ϖ e := (AddSubgroup.mem_addSubgroupOf).mp hq
      have h1 : ψ (w bb y - w bb x) * ψ (-(w bb y)) = ψ (-(w bb y)) := by
        rw [← AddChar.map_add_eq_mul, show w bb y - w bb x + -(w bb y) = -(w bb x) by ring]
        exact (hb' bb).symm
      have h1' : ψ (w bb y - w bb x) = 1 := mul_right_cancel₀ (hψne _) (by rw [h1, one_mul])
      obtain ⟨hiy, hfy⟩ := hw0 _ hΓ0 y hya
      obtain ⟨hix, hfx⟩ := hw0 _ hΓ0 x hxa
      have hs : δ * Matrix.trace ((-Γ + Γf bb) * Φ y) - δ * Matrix.trace ((-Γ + Γf bb) * Φ x) ∈ Formalism.UG.intL L :=
        (Formalism.UG.intL L).sub_mem hiy hix
      have hsf : σ (δ * Matrix.trace ((-Γ + Γf bb) * Φ y) - δ * Matrix.trace ((-Γ + Γf bb) * Φ x)) =
          δ * Matrix.trace ((-Γ + Γf bb) * Φ y) - δ * Matrix.trace ((-Γ + Γf bb) * Φ x) := by
        rw [map_sub, hfy, hfx]
      have e2 : δ * Matrix.trace (Γ * (Φ y - Φ x)) = (w bb y - w bb x) +
          -(δ * Matrix.trace ((-Γ + Γf bb) * Φ y) - δ * Matrix.trace ((-Γ + Γf bb) * Φ x)) := by
        simp only [w, Matrix.mul_sub, Matrix.add_mul, Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg]
        ring
      rw [e2, AddChar.map_add_eq_mul, h1', (hψ1 _ hs hsf).2, one_mul]
end GlobalTheory.Hk3.GramSep
