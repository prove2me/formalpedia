-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.dual_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:12:53.688916+00:00
-- url     : https://prove2.me/submissions/5c61fac2-7a96-486f-89e1-85091bd96a0d

import Mathlib
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
import Theorems.hex_b8.hex_9c.Thm_PI_UnitaryDimensionFormula_NormCutK_reference_repr_mem_lattice
import Theorems.hex_2c.hex_b7.Thm_PI_UnitaryDimensionFormula_NormCutK_T_gen
import Theorems.hex_8e.hex_ce.Thm_PI_UnitaryDimensionFormula_NormCutK_Z_of_sym
import Theorems.hex_45.hex_84.Thm_PI_UnitaryDimensionFormula_NormCutK_hA_bw_bw
import Theorems.hex_38.hex_1f.Thm_PI_UnitaryDimensionFormula_NormCutK_hA_bwd_bwd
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
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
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
import Theorems.hex_8d.hex_40.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_sigA
import Theorems.hex_e2.hex_38.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_smul_mem_mL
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
open scoped Classical ComplexConjugate TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence Matrix
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution {v : VA X.B.I} (hv : v ∈ X.B.I.Lf) : v - repr0 X v ∈ mL X.B.I X.B.g := by
  have sym : ∀ {u w : VA X.B.I}, ZMod' X.B.I X.B.g (hA X.B.I w u) → ZMod' X.B.I X.B.g (hA X.B.I u w) :=
    fun {u w} h => by
      have := Z_of_sym X (u := u) (w := w) (c := 0) (by rwa [map_zero, sub_zero])
      rwa [sub_zero] at this
  have mem_e : ∀ b, X.e0 b ∈ ReprSub X := fun b => by
    refine T_gen X (X.e0 b) (fun a => if a = b then 1 else 0) 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_
    · simp [ite_smul]
    · intro a
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl]
        exact Z_of_sym X (by rw [map_one]; simpa using (X.gramIntegral a a).2.2)
      · rw [if_neg hab, sub_zero]
        exact sym (by simpa [Ne.symm hab] using (X.gramIntegral b a).2.2)
    · intro a; simpa using (X.gramIntegral a b).1
    · simpa using sym (X.formsAtZero.2 b).1
    · intro l; simpa using sym ((X.weightVectorsIntegral l).2.2 b).2.2.1
    · intro l; simpa using sym ((X.weightVectorsIntegral l).2.2 b).1
  have mem_f : ∀ b, X.f0 b ∈ ReprSub X := fun b => by
    refine T_gen X (X.f0 b) 0 (fun a => if a = b then 1 else 0) 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_
    · simp [ite_smul]
    · intro a; simpa using (X.gramIntegral a b).2.1
    · intro a; exact (X.gramIntegral a b).2.2
    · simpa using sym (X.formsAtZero.2 b).2
    · intro l; simpa using sym ((X.weightVectorsIntegral l).2.2 b).2.2.2
    · intro l; simpa using sym ((X.weightVectorsIntegral l).2.2 b).2.1
  have zeta_mem_function_algebra : X.z0 ∈ ReprSub X := by
    refine T_gen X X.z0 0 0 (-1) 0 0 ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · intro a; simpa using (X.formsAtZero.2 a).2
    · intro a; simpa using (X.formsAtZero.2 a).1
    · rw [sub_neg_eq_add]; exact X.formsAtZero.1
    · intro l; simpa using sym (X.weightVectorsIntegral l).2.1
    · intro l; simpa using sym (X.weightVectorsIntegral l).1
  have mem_bw : ∀ m, X.bw m ∈ ReprSub X := fun m => by
    refine T_gen X (X.bw m) 0 0 0 (fun l => if l = m then X.ew else 0) 0 ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ite_smul] using X.bw_w m
    · intro a; simpa using ((X.weightVectorsIntegral m).2.2 a).2.1
    · intro a; simpa using ((X.weightVectorsIntegral m).2.2 a).1
    · simpa using (X.weightVectorsIntegral m).1
    · intro l; exact X.bw_dual l m
    · intro l; rw [hA_bw_bw X l m]; simpa using Z_zero X.B.I X.B.g
  have mem_bwd : ∀ m, X.bwd m ∈ ReprSub X := fun m => by
    refine T_gen X (X.bwd m) 0 0 0 0 (fun l => if l = m then sigA X.B.I X.ew else 0) ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ite_smul] using X.bwd_w m
    · intro a; simpa using ((X.weightVectorsIntegral m).2.2 a).2.2.2
    · intro a; simpa using ((X.weightVectorsIntegral m).2.2 a).2.2.1
    · simpa using (X.weightVectorsIntegral m).2.1
    · intro l; rw [hA_bwd_bwd X l m]; simpa using Z_zero X.B.I X.B.g
    · intro l
      refine Z_of_sym X ?_
      by_cases hlm : l = m
      · subst hlm
        rw [if_pos rfl, sigA_sigA]
        simpa using X.bw_dual l l
      · rw [if_neg hlm, map_zero]
        simpa [Ne.symm hlm] using X.bw_dual m l
  have hmL : mL X.B.I X.B.g ≤ ReprSub X := by
    unfold mL
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    show _ - repr0 X _ ∈ mL X.B.I X.B.g
    rw [reference_repr_smul, ← smul_sub]
    exact smul_mem_mL X.B.I (sub_mem hx (reference_repr_mem_lattice X hx))
  have hS : (Set.range X.e0 ∪ Set.range X.f0 ∪ {X.z0} ∪ Set.range X.bw ∪ Set.range X.bwd) ⊆
      (ReprSub X : Set (VA X.B.I)) := by
    rintro _ ((((⟨b, rfl⟩ | ⟨b, rfl⟩) | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩)
    exacts [mem_e b, mem_f b, zeta_mem_function_algebra, mem_bw m, mem_bwd m]
  have hv' : v ∈ Submodule.span (IntAf X.B.I.F X.B.I.E)
      (Set.range X.e0 ∪ Set.range X.f0 ∪ {X.z0} ∪ Set.range X.bw ∪ Set.range X.bwd) ⊔
        mL X.B.I X.B.g := X.latticeSpan v hv
  exact (sup_le (Submodule.span_le.2 hS) hmL) hv'
end PI.UnitaryDimensionFormula.NormCutK
