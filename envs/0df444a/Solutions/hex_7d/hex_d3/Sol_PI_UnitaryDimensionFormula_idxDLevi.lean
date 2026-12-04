-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.idxDLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:25:21.177455+00:00
-- url     : https://prove2.me/submissions/1b6506a1-7e51-4348-a506-afef6520b042

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_8a.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DualBetaReferenceCongruence
import Definitions.hex_10.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxKLevi
import Theorems.hex_a8.hex_53.Thm_P2M_RH_PI_UnitaryDimensionFormula_sMat_mulVec_bfdf5c26d9a98e66
import Theorems.hex_a0.hex_89.Thm_PI_UnitaryDimensionFormula_tmul_one_mem
import Theorems.hex_f2.hex_8c.Thm_PI_UnitaryDimensionFormula_resT_congr
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_6b.hex_21.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Z_sum
import Theorems.hex_25.hex_71.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_int
import Theorems.hex_5e.hex_ee.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_smul_left
import Theorems.hex_5b.hex_b5.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hL_apply
import Theorems.hex_06.hex_08.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_tmul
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace PI.UnitaryDimensionFormula
theorem _root_.solution : IdxDLevi := by
  intro D X TR e he b bs hF hL hC C C' _ hCint v i j
  have hew := X.ew_int
  have hbwd : ∀ l, X.bwd l ∈ X.B.I.Lf := fun l => (X.vectorsInLattice.2.2 l).2
  have he1 : ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] e) ∈ IntAf X.B.I.F X.B.I.E := tmul_one_mem he.1
  have hεint : epsX X e * C i j ∈ IntAf X.B.I.F X.B.I.E := mul_mem (mul_mem he1 hew) (hCint i j).1
  apply resT_congr TR v hεint
  have hh : ∀ x y : VA X.B.I, Formalism.UG.hform (sigA X.B.I) (JA X.B.I) x y = hA X.B.I x y := fun _ _ => rfl
  have hsig1 : sigA X.B.I ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] e) = (1 : X.B.I.E) ⊗ₜ[X.B.I.F] e := by
    rw [unitaryCongruence.sigA_tmul, star_one]
  have hzero : ∀ q, hA X.B.I (b q) (X.bw j) = 0 := by
    intro q
    rw [hF.2.2.1 q, X.bw_w j, unitaryCongruence.hA_smul_left, unitaryCongruence.hA_smul_right]
    unfold epsX
    rw [map_mul, hsig1]
    have := X.ew_orth
    linear_combination ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] e) * hA X.B.I (b q) (X.bw j) * this
  have hexp : hA X.B.I (X.bwd i) (sMat (sigA X.B.I) (JA X.B.I) b bs C (C'.map (sigA X.B.I))ᵀ *ᵥ X.bw j) =
      hA X.B.I (X.bwd i) (X.bw j) +
        ∑ p, ∑ q, (C - 1) p q * hA X.B.I (bs q) (X.bw j) * hA X.B.I (X.bwd i) (b p) := by
    rw [sMat_mulVec]
    simp only [hh]
    rw [← unitaryCongruence.hL_apply]
    simp only [map_add, map_sum, map_smul, unitaryCongruence.hL_apply, smul_eq_mul, hzero, mul_zero, zero_mul,
      add_zero]
  rw [hexp]
  have hCm : ∀ p q, (C - 1) p q ∈ IntAf X.B.I.F X.B.I.E := by
    intro p q
    rw [Matrix.sub_apply, Matrix.one_apply]
    refine sub_mem (hCint p q).1 ?_
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  set S1 := ∑ p, ∑ q, (C - 1) p q * hA X.B.I (bs q) (X.bw j) * hA X.B.I (X.bwd i) (b p) with hS1
  set S2 := ∑ p, ∑ q, (C - 1) p q * ((if q = j then X.ew else 0) * (if i = p then X.ew else 0)) with hS2
  have key1 : ZMod' X.B.I X.B.g (S1 - S2) := by
    have eq : S1 - S2 = ∑ p, ∑ q, (C - 1) p q * (hA X.B.I (bs q) (X.bw j) * hA X.B.I (X.bwd i) (b p) -
        (if q = j then X.ew else 0) * (if i = p then X.ew else 0)) := by
      rw [hS1, hS2]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [eq]
    refine unitaryCongruence.Z_sum X.B.I X.B.g _ _ fun p _ => unitaryCongruence.Z_sum X.B.I X.B.g _ _ fun q _ => ?_
    refine unitaryCongruence.Z_smul X.B.I X.B.g (hCm p q) ?_
    have eq2 : hA X.B.I (bs q) (X.bw j) * hA X.B.I (X.bwd i) (b p) -
        (if q = j then X.ew else 0) * (if i = p then X.ew else 0) =
        hA X.B.I (X.bwd i) (b p) * (hA X.B.I (bs q) (X.bw j) - if q = j then X.ew else 0) +
        (if q = j then X.ew else 0) * (hA X.B.I (X.bwd i) (b p) - if i = p then X.ew else 0) := by ring
    rw [eq2]
    refine unitaryCongruence.Z_add X.B.I X.B.g (unitaryCongruence.Z_smul X.B.I X.B.g
      (unitaryCongruence.hA_int X.B.I (hbwd i) (hL p).1) (hC q j).1) (unitaryCongruence.Z_smul X.B.I X.B.g ?_ (hC i p).2)
    split_ifs
    · exact hew
    · exact zero_mem _
  have hsum : S2 = (C - 1) i j * X.ew := by
    rw [hS2]
    simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', X.ew_idem]
  obtain ⟨t, ht, het⟩ := he.2.2.1
  have hlast : ZMod' X.B.I X.B.g ((if i = j then X.ew else 0) + (C - 1) i j * X.ew - epsX X e * C i j) := by
    refine ⟨((1 : X.B.I.E) ⊗ₜ[X.B.I.F] t) * X.ew * C i j,
      mul_mem (mul_mem (tmul_one_mem ht) hew) (hCint i j).1, ?_⟩
    have hg : (1 : X.B.I.E) ⊗ₜ[X.B.I.F] ((X.B.g : Af X.B.I.F)) = (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) := by
      rw [← Algebra.TensorProduct.includeRight_apply (R := X.B.I.F) (A := X.B.I.E), map_natCast]
    have h1 : (1 : X.B.I.E) ⊗ₜ[X.B.I.F] (1 - e) =
        (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] t) := by
      rw [het, ← hg, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have h2 : (1 : X.B.I.E) ⊗ₜ[X.B.I.F] (1 - e) = 1 - (1 : X.B.I.E) ⊗ₜ[X.B.I.F] e := by
      rw [TensorProduct.tmul_sub, Algebra.TensorProduct.one_def]
    have h3 : (1 : X.B.I.E) ⊗ₜ[X.B.I.F] e =
        1 - (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] t) := by
      rw [← h1, h2]; ring
    unfold epsX
    rw [Matrix.sub_apply, Matrix.one_apply, h3]
    split_ifs <;> ring
  have eqF : hA X.B.I (X.bwd i) (X.bw j) + S1 - epsX X e * C i j =
      (hA X.B.I (X.bwd i) (X.bw j) - if i = j then X.ew else 0) + (S1 - S2) + (S2 - (C - 1) i j * X.ew) +
        ((if i = j then X.ew else 0) + (C - 1) i j * X.ew - epsX X e * C i j) := by ring
  have h0 : S2 - (C - 1) i j * X.ew = 0 := by rw [hsum, sub_self]
  rw [eqF, h0, add_zero]
  exact unitaryCongruence.Z_add X.B.I X.B.g (unitaryCongruence.Z_add X.B.I X.B.g (X.bw_dual i j) key1) hlast
end PI.UnitaryDimensionFormula
