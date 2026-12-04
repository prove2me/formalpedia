-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Choice.isHaarOn_muS_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:35:53.89223+00:00
-- url     : https://prove2.me/submissions/cbdc4802-b3ff-43b3-a869-9d094ec8d801

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Theorems.hex_c9.hex_45.Thm_Formalism_L2_SG_Pf_Choice_measurable_mulF
import Theorems.hex_c1.hex_36.Thm_Formalism_L2_SG_Pf_Choice_measurable_aff
import Theorems.hex_83.hex_31.Thm_Formalism_L2_SG_Pf_Choice_uw_inv_mem
import Theorems.hex_0b.hex_4d.Thm_Formalism_L2_SG_Pf_Choice_uw_inv_mul
import Theorems.hex_93.hex_b5.Thm_Formalism_L2_SG_Pf_Choice_uw_mul_inv
import Theorems.hex_3a.hex_59.Thm_Formalism_L2_SG_Pf_Choice_uw_inv_inv
import Theorems.hex_2a.hex_79.Thm_Formalism_L2_SG_Pf_Choice_conj_haarLie
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_92.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_measurable_lmulM
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_0e.hex_48.Thm_Formalism_FourierDecayAlt_P_b2_conjInvRaw_proof
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_90.hex_1d.Thm_Formalism_L2_SG_Pf_WFL_measurable_lmulM
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_a5.hex_fe.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_inv_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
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
import Theorems.hex_e0.hex_8d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_weyl_compact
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
import Theorems.hex_9e.hex_ff.Thm_quotient_measure_unitary_group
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Choice
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Choice
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {μW : Measure (Mt k r)} (hW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW) (hW1 : μW Set.univ = 1)
    {μN : Measure (Mt k r)} (hNB : Formalism.FourierDecayAlt.B.IsHaarOn (Nset k r) μN) :
    Formalism.MainNotions.S.IsHaarOn (Sset k r z) (Formalism.MainNotions.S.muS μW μN) := by
  have hNfc : ∀ K : Set (Mt k r), IsCompact K → μN K < ⊤ := hNB.finite_compact
  have : IsFiniteMeasureOnCompacts μN := ⟨hNB.finite_compact⟩
  have hN : Formalism.MainNotions.S.IsHaarOn (Nset k r) μN := ⟨inferInstance, hNB.ne_zero, hNB.conc, hNB.left⟩
  have conj_haarLie : ∀ {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}, h ∈ UWset k r z →
      μN.map (conjM h) = μN := fun {h} hh => Formalism.FourierDecayAlt.P.b2_conjInvRaw_proof k r z μN hz hT hNB h hh
  obtain ⟨hWsf, hWne, hWcon, hWinv⟩ := hW
  obtain ⟨hNsf, hNne, hNcon, hNinv⟩ := hN
  have : IsFiniteMeasure μW := ⟨by rw [hW1]; exact ENNReal.one_lt_top⟩
  have hmul := measurable_mulF (k := k) (r := r)
  have hSG := quotient_measure_unitary_group k r z hz hT
  have hUWc : IsCompact {x : Mt k r | Matrix.of x ∈ UWset k r z} := PI.QuotSetU.UnitaryGroupMassFormula.unitary_weyl_compact k r z hz hT
  have hUWm : MeasurableSet {x : Mt k r | Matrix.of x ∈ UWset k r z} := hUWc.isClosed.measurableSet
  have hUWn : μW {x : Mt k r | Matrix.of x ∈ UWset k r z}ᶜ = 0 := by rw [Set.compl_ofPred]; exact hWcon

  have hfc : IsFiniteMeasureOnCompacts (Formalism.MainNotions.S.muS μW μN) := by
    refine ⟨fun K hK => ?_⟩
    let iv : Mt k r × Mt k r → Mt k r := fun p => (Hpk k r * (Matrix.of p.1)ᴴ * Hpk k r * Matrix.of p.2 : Mt k r)
    have hivc : Continuous iv := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [iv, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
      fun_prop
    have hK'c : IsCompact (iv '' ({x : Mt k r | Matrix.of x ∈ UWset k r z} ×ˢ K)) :=
      (hUWc.prod hK).image hivc
    have hsub : (fun p : Mt k r × Mt k r => (fun i j => (Matrix.of p.1 * Matrix.of p.2) i j : Mt k r)) ⁻¹' K ⊆
        (Set.univ ×ˢ (iv '' ({x : Mt k r | Matrix.of x ∈ UWset k r z} ×ˢ K))) ∪
          ({x : Mt k r | Matrix.of x ∈ UWset k r z}ᶜ ×ˢ Set.univ) := by
      intro p hp
      by_cases h1 : Matrix.of p.1 ∈ UWset k r z
      · refine Or.inl ⟨trivial, ⟨(p.1, fun i j => (Matrix.of p.1 * Matrix.of p.2) i j), ⟨h1, hp⟩, ?_⟩⟩
        show (Hpk k r * (Matrix.of p.1)ᴴ * Hpk k r * (Matrix.of p.1 * Matrix.of p.2) : Mt k r) = p.2
        rw [← Matrix.mul_assoc, (Formalism.MainNotions.S.Inh.unitary_stabilizer_inv_mem z _ h1).2, Matrix.one_mul]
        rfl
      · exact Or.inr ⟨h1, trivial⟩
    rw [Formalism.MainNotions.S.muS, Measure.map_apply hmul hK.isClosed.measurableSet]
    refine lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_union_le _ _) ?_)
    rw [Measure.prod_prod, Measure.prod_prod, hUWn, zero_mul, add_zero]
    exact ENNReal.mul_lt_top (measure_lt_top μW _) (hNfc _ hK'c)
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro h0
    have h2 := congrArg (fun μ : Measure (Mt k r) => μ Set.univ) h0
    simp only [Formalism.MainNotions.S.muS, Measure.map_apply hmul MeasurableSet.univ, Set.preimage_univ, Measure.coe_zero,
      Pi.zero_apply] at h2
    rw [← Set.univ_prod_univ, Measure.prod_prod, hW1, one_mul] at h2
    exact hNne (Measure.measure_univ_eq_zero.mp h2)
  · have hScl : IsClosed {x : Mt k r | Matrix.of x ∈ Sset k r z} := hSG.2.1.1
    have hSc : MeasurableSet {x : Mt k r | Matrix.of x ∉ Sset k r z} := by
      rw [← Set.compl_ofPred]; exact hScl.isOpen_compl.measurableSet
    rw [Formalism.MainNotions.S.muS, Measure.map_apply hmul hSc]
    refine measure_mono_null (t := ({x : Mt k r | Matrix.of x ∈ UWset k r z}ᶜ ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {x : Mt k r | Matrix.of x ∉ Nset k r})) ?_ ?_
    · intro p hp
      by_contra hc
      simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true,
        true_and, not_or, not_not] at hc
      exact hp ⟨_, hc.1, _, hc.2, rfl⟩
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hUWn, zero_mul]
      · rw [Measure.prod_prod, hNcon, mul_zero]
  · intro s hs
    obtain ⟨h0, hh0, n0, hn0, rfl⟩ := hs
    have hlm : ∀ a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, Measurable (lmulM (k := k) (r := r) a) :=
      fun a => Formalism.L2.SG.Pf.WFL.measurable_lmulM a
    have hcm : ∀ a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, Measurable (conjM (k := k) (r := r) a) :=
      fun a => measurable_aff a a⁻¹
    ext A hA
    have hA1 : MeasurableSet (lmulM (h0 * n0) ⁻¹' A) := hlm _ hA
    rw [Measure.map_apply (hlm _) hA, Formalism.MainNotions.S.muS, Measure.map_apply hmul hA1, Measure.map_apply hmul hA,
      Measure.prod_apply (hmul hA1), Measure.prod_apply (hmul hA)]
    set F : Mt k r × Mt k r → Mt k r := fun p => (fun i j => (Matrix.of p.1 * Matrix.of p.2) i j : Mt k r) with hF
    set Ψ : Mt k r → ℝ≥0∞ := fun h => μN (Prod.mk h ⁻¹' (F ⁻¹' A)) with hΨ
    have hΨm : Measurable Ψ := measurable_measure_prodMk_left (hmul hA)
    have hstep : ∀ h : Mt k r, Matrix.of h ∈ UWset k r z →
        μN (Prod.mk h ⁻¹' (F ⁻¹' (lmulM (h0 * n0) ⁻¹' A))) = Ψ (lmulM h0 h) := by
      intro h hh
      set H : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ := Matrix.of h with hH
      have hB1 : MeasurableSet (aff (h0 * n0) H ⁻¹' A) := measurable_aff _ _ hA
      have hB2 : MeasurableSet (aff h0 H ⁻¹' A) := measurable_aff _ _ hA
      have hB3 : MeasurableSet (Prod.mk (lmulM h0 h) ⁻¹' (F ⁻¹' A)) := measurable_prodMk_left (hmul hA)
      have e1 : Prod.mk h ⁻¹' (F ⁻¹' (lmulM (h0 * n0) ⁻¹' A)) = conjM H ⁻¹' (aff (h0 * n0) H ⁻¹' A) := by
        ext n
        simp only [Set.mem_preimage]
        have : lmulM (h0 * n0) (F (h, n)) = aff (h0 * n0) H (conjM H n) := by
          show (h0 * n0) * (H * Matrix.of n) = (h0 * n0) * (H * Matrix.of n * H⁻¹) * H
          rw [Matrix.mul_assoc (h0 * n0) (H * Matrix.of n * H⁻¹) H, Matrix.mul_assoc (H * Matrix.of n) H⁻¹ H,
            uw_inv_mul hh, Matrix.mul_one]
        rw [this]
      have e2 : aff (h0 * n0) H ⁻¹' A = lmulM n0 ⁻¹' (aff h0 H ⁻¹' A) := by
        ext m
        simp only [Set.mem_preimage]
        have : aff (h0 * n0) H m = aff h0 H (lmulM n0 m) := by
          show h0 * n0 * Matrix.of m * H = h0 * (n0 * Matrix.of m) * H
          rw [Matrix.mul_assoc h0 n0]
        rw [this]
      have e3 : aff h0 H ⁻¹' A = conjM H⁻¹ ⁻¹' (Prod.mk (lmulM h0 h) ⁻¹' (F ⁻¹' A)) := by
        ext m
        simp only [Set.mem_preimage]
        have : aff h0 H m = F (lmulM h0 h, conjM H⁻¹ m) := by
          show h0 * Matrix.of m * H = h0 * H * (H⁻¹ * Matrix.of m * H⁻¹⁻¹)
          rw [uw_inv_inv hh, ← Matrix.mul_assoc (h0 * H) (H⁻¹ * Matrix.of m) H, ← Matrix.mul_assoc (h0 * H) H⁻¹,
            Matrix.mul_assoc h0 H H⁻¹, uw_mul_inv hh, Matrix.mul_one]
        rw [this]
      rw [e1, ← Measure.map_apply (hcm H) hB1, conj_haarLie hh, e2, ← Measure.map_apply (hlm n0) hB2,
        hNinv n0 hn0, e3, ← Measure.map_apply (hcm H⁻¹) hB3, conj_haarLie (uw_inv_mem hh)]
    have hae : ∀ᵐ h ∂μW, Matrix.of h ∈ UWset k r z := by
      rw [ae_iff]; simpa using hWcon
    calc ∫⁻ h, μN (Prod.mk h ⁻¹' (F ⁻¹' (lmulM (h0 * n0) ⁻¹' A))) ∂μW = ∫⁻ h, Ψ (lmulM h0 h) ∂μW :=
          lintegral_congr_ae (by filter_upwards [hae] with h hh; exact hstep h hh)
      _ = ∫⁻ h, Ψ h ∂(μW.map (lmulM h0)) := (lintegral_map hΨm (hlm h0)).symm
      _ = ∫⁻ h, Ψ h ∂μW := by rw [hWinv h0 hh0]
end Formalism.L2.SG.Pf.Choice
