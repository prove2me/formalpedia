-- Prove2me | solution 1 for GlobalTheory.HarmModule.harmonicModule_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:14:02.230055+00:00
-- url     : https://prove2.me/submissions/f10e36f4-f0b3-47df-948d-6ffc8fce4250

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairKEquivariantOfLieAlgebraCompat
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_ff.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixUnitStableSubspaceOfExtremalStatement
import Definitions.hex_8b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemISupInfWeightSubmoduleOfDiagonalStableStatement
import Definitions.hex_30.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKilledByLowerNilradicalActBlockDiagonalStatement
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CasimirScalarOnModuleGeneratedKilledByLowerStatement
import Definitions.hex_68.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentredHarishChandraParameterIsParamBlattnerStatement
import Definitions.hex_3d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqCentredHarishChandraParameterSubRhoSqStatement
import Definitions.hex_8b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaExtremalFirstMemberStatement
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaMemHighestWeightSecondStatement
import Definitions.hex_d0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicHighestWeightEqLowestKTypeHighestWeightStatement
import Definitions.hex_22.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubrepClosureAnalyticVectorsStatement
import Definitions.hex_4c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCentralCircleDistinctGradedEigenStatement
import Definitions.hex_91.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHCModuleOfGradedDenseGKStatement
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleCompletionOfGradedIrreducibleGKStatement
import Definitions.hex_5b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpTwoOfCoshDecayUnitaryPQCoverStatement
import Definitions.hex_97.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEquivariantTensorMapOfCyclicCommutingStatement
import Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantInnerFormsProportionalWeightLineStatement
import Definitions.hex_d7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntertwinerMapHighestWeightVectorCompactStatement
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactCoverUnHcModuleFiniteDimIrreducibleStatement
import Definitions.hex_bf.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockTensorIntertwinerUniqueAndRangeStatement
import Definitions.hex_bb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleOfWeightLineStatement
import Definitions.hex_44.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHighestWeightVectorOfKStableStatement
import Definitions.hex_ce.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubmoduleStatement
import Definitions.hex_dc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KTypesUnitaryLowestWeightInConeStatement
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockIntertwinerCommutesUnitaryAndExtendsStatement
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowestKTypeOfIrreducibleGeneratedModuleStatement
import Definitions.hex_79.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKTranslate
import Theorems.hex_5b.hex_20.Thm_GlobalTheory_HarmModule_subset_genSub
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_HarmModule_genSub_stable
import Theorems.hex_2a.hex_0d.Thm_GlobalTheory_HarmModule_cyclic
import Theorems.hex_62.hex_7f.Thm_GlobalTheory_HarmModule_globalize
import Theorems.hex_3e.hex_b2.Thm_GlobalTheory_HarmModule_exists_fdeg
import Theorems.hex_3e.hex_59.Thm_GlobalTheory_HarmModule_pow_intw
import Theorems.hex_ec.hex_6b.Thm_GlobalTheory_HarmModule_om_bound
import Theorems.hex_1d.hex_f0.Thm_GlobalTheory_HarmModule_adj_fst
import Theorems.hex_e4.hex_f4.Thm_GlobalTheory_HarmModule_adj_snd
import Theorems.hex_f3.hex_6e.Thm_GlobalTheory_HarmModule_zero_iff
import Theorems.hex_a6.hex_ff.Thm_GlobalTheory_HarmModule_rkCompact_inj
import Theorems.hex_67.hex_c6.Thm_GlobalTheory_HarmModule_rkCompact_lt
import Theorems.hex_19.hex_07.Thm_GlobalTheory_HarmModule_exists_compact
import Theorems.hex_72.hex_2a.Thm_GlobalTheory_HarmModule_exists_lowest
import Theorems.hex_89.hex_b9.Thm_GlobalTheory_HarmModule_one_mem_Kset
import Theorems.hex_72.hex_64.Thm_GlobalTheory_HarmModule_coef_decay
import Theorems.hex_c9.hex_83.Thm_GlobalTheory_HarmModule_harmonicMaps_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_94.hex_09.Thm_GlobalTheory_FockEmbExp_smul_mem
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_FockUniq_genSub_stable
import Theorems.hex_a0.hex_57.Thm_GlobalTheory_FockUniq_subset_genSub
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_34.hex_3f.Thm_GlobalTheory_LowestCone_mem_hw
import Theorems.hex_0a.hex_63.Thm_GlobalTheory_RealPar_DerivedAdjoint_derived_adjoint
import Theorems.hex_ea.hex_86.Thm_GlobalTheory_T_centredHarishChandraParameter_isParam_blattner
import Theorems.hex_9d.hex_6a.Thm_GlobalTheory_T_compactCoverUn_hcModule_finiteDim_irreducible
import Theorems.hex_76.hex_53.Thm_GlobalTheory_T_exists_equivariant_tensor_map_of_cyclic_commuting
import Theorems.hex_9f.hex_b4.Thm_GlobalTheory_T_exists_intertwiner_map_highestWeightVector_compact
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_T_fockOperators_lie_representation_commute
import Theorems.hex_1a.hex_dd.Thm_GlobalTheory_T_fock_derived_actions_tensor_members
import Theorems.hex_2f.hex_96.Thm_GlobalTheory_T_invariant_inner_forms_proportional_weight_line
import Theorems.hex_d3.hex_88.Thm_GlobalTheory_T_memLp_two_of_cosh_decay_unitaryPQCover
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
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
open GlobalTheory GlobalTheory.HarmModule
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory GlobalTheory.FockTensor
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
variable {p q : ℕ}
namespace GlobalTheory.HarmModule
theorem _root_.solution (hdec : GlobalTheory.IndefiniteRowSideFullHecke.FockSingularValues.HarmonicDecay) (hint : GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.CoshIntegral) :
    HarmonicModule := by
  intro p q n hn hpq ap am hap ham hap1 ham1 T0 T1 T2 F
  obtain ⟨M₁, i, v, W, hi, hv, he, hvW, hv0, hvw, hline, hlow, hone, hcas, hcone, N, hN1, hN2, hN3⟩ :=
    exists_lowest F hn ap am hap ham hap1 ham1
  obtain ⟨σ, j₁, J, hσ, hHC, hd, hJ, hG⟩ := globalize hpq T1 (repFst F) M₁ (F.ι ∘ₗ i) (F.ι_inj.comp hi)
    (fun Y hY x => by
      simp only [LinearMap.comp_apply, he]
      exact (GlobalTheory.T.fock_derived_actions_tensor_members p q n 0 T0 T1 T2 F).2.1 Y hY (i x))
    (fun Y _ y => by
      simp only [LinearMap.comp_apply, pow_intw i _ _ (he Y)]
      exact om_bound F _ (i y))
    hlow.1 N _ hN1 hN2 hN3
  haveI := hlow.2.1
  have hdecay := coef_decay hdec hpq F σ M₁ j₁ hHC.2.2 W hlow.2.2.1 i J hJ hG
    fun e h a b => (zero_iff hi he).1 (hlow.2.2.2.2.2.2.1 e h a b)
  have hjv : j₁ v ≠ 0 := (map_ne_zero_iff j₁ hHC.1).2 hv0
  obtain ⟨d, hd0, hschur⟩ := exists_fdeg T1 σ hσ (j₁ v) hjv
    (GlobalTheory.T.memLp_two_of_cosh_decay_unitaryPQCover hint p q n hn T1 _ (‖j₁ v‖ * ‖j₁ v‖) (continuous_const.inner (σ.cont _)) fun k hk X hX => by
      have := hdecay k hk 1 (one_mem_Kset T1) X hX ⟨v, hvW⟩ ⟨v, hvW⟩
      rw [mul_one] at this
      exact this.trans_eq (by ring))
  let D : DSRep T1 :=
    { U := σ, nontriv := hσ.1, irred := hσ.2, fdeg := d, fdeg_pos := hd0, schur := hschur, HK := M₁, ι := j₁
      ι_inj := hHC.1, ι_range := hHC.2.1, der := hHC.2.2 }
  obtain ⟨hpar, hbl, -⟩ := GlobalTheory.T.centredHarishChandraParameter_isParam_blattner p q n hn ap am hap ham hap1 ham1
  obtain ⟨M₂, i₂, v₂, hirr₂, hv₂, hi₂, he₂, τ₀, j₀, w₀, hτ₀⟩ := exists_compact F hn ap am hap ham
  refine ⟨D, W, hlow, hbl, ⟨hpar, hbl ▸ hone, hcas, hcone⟩, hdecay, ?_, ⟨τ₀, M₂, j₀, w₀, hτ₀⟩, ?_⟩
  · have h0 : ‖j₁ v‖ ≠ 0 := norm_ne_zero_iff.2 hjv
    refine ⟨⟨((‖j₁ v‖⁻¹ : ℝ) : ℂ) • v, W.smul_mem _ hvW⟩, Submodule.smul_mem _ _ hvw, ?_⟩
    change ‖j₁ (((‖j₁ v‖⁻¹ : ℝ) : ℂ) • v)‖ = 1
    rw [map_smul, norm_smul]
    simp [h0]
  rintro τ M j v0 ⟨hτ, hM, hv0', hv1⟩ e0 he0w he01
  change ‖j₁ (e0 : M₁.V)‖ = 1 at he01
  have he0 : (e0 : M₁.V) ≠ 0 := fun h => by simp [h] at he01
  obtain ⟨-, hirr, -, -⟩ := GlobalTheory.T.compactCoverUn_hcModule_finiteDim_irreducible n (by omega) T2 τ M j hτ hM (nontrivial_of_ne v0 0 hv0'.1)
  obtain ⟨f, hf1, hf2⟩ := GlobalTheory.T.exists_intertwiner_map_highestWeightVector_compact n M M₂ _ v0 v₂ hirr hirr₂ hv0' hv₂
  obtain ⟨c, hc⟩ := hline _ he0w
  have hc0 : c ≠ 0 := fun h => he0 (by rw [hc, h, zero_smul])
  have hve : v = c⁻¹ • (e0 : M₁.V) := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have gen : ∀ {a b : ℕ} (A : GKMod a b), IrrGK A → ∀ x : A.V, x ≠ 0 → genSub A.act {x} = ⊤ :=
    fun A hA x hx => (hA.2 _ (genSub_stable _)).resolve_left fun h =>
      hx (by simpa [h] using subset_genSub (act := A.act) {x} rfl)
  have hg1 := gen M₁ hlow.1 _ he0
  have hg2 := gen M hirr _ hv0'.1
  have hΔ : (c⁻¹ • i) (e0 : M₁.V) = delta hn ap am := by
    rw [← hv, hve, map_smul, LinearMap.smul_apply]
  have hΔ' : (i₂ ∘ₗ f) v0 = delta hn ap am := by rw [LinearMap.comp_apply, hf1, hi₂]
  have he₂' : ∀ Z y, (i₂ ∘ₗ f) (M.act Z y) = fockAct2 p q n 0 Z ((i₂ ∘ₗ f) y) := fun Z y => by
    simp only [LinearMap.comp_apply, hf2, he₂]
  obtain ⟨I, hI1, hI2, hI3, hI4⟩ := GlobalTheory.T.exists_equivariant_tensor_map_of_cyclic_commuting p q n 0 (Pol p q n 0) _ _ (GlobalTheory.T.fockOperators_lie_representation_commute p q n 0).2.2.2 M₁ M
    (c⁻¹ • i) (i₂ ∘ₗ f) (fun Z x => by simp only [LinearMap.smul_apply, he, map_smul]) he₂' e0 v0 hg1 hg2
    (hΔ.trans hΔ'.symm)
  have hline2 : ∀ x ∈ wtSub M.act (wtH n ap am), ∃ c : ℂ, x = c • v0 :=
    (cyclic M τ.H j hM.1 (GlobalTheory.RealPar.DerivedAdjoint.derived_adjoint n 0 T2 τ M j hM.2.2) (rkCompact n)
      rkCompact_inj _ v0 hv0'.1 hv0'.2.1
      (fun a b h => (GlobalTheory.TensorHW.mem_hw.1 hv0'.2).2 a b (rkCompact_lt h)) hg2).2.1
  have hf₂ := GlobalTheory.T.invariant_inner_forms_proportional_weight_line n 0 M τ.H F.H j (F.ι ∘ₗ i₂ ∘ₗ f) (F.ι ∘ₗ i₂ ∘ₗ f)
    (GlobalTheory.RealPar.DerivedAdjoint.derived_adjoint n 0 T2 τ M j hM.2.2)
    (fun Z x y => by
      simp only [LinearMap.comp_apply (f := F.ι), he₂']
      exact adj_snd F Z _ _) _ v0 hv0'.2.1 hline2 hg2 hv1
  simp only [LinearMap.comp_apply (f := F.ι), hΔ'] at hf₂
  refine ⟨_, I, harmonicMaps_of (by omega) F D W _ hlow hd τ M j _ (fun h => hv0 (hi (by rw [hv, h, map_zero])))
    e0 v0 hτ hM hirr (fun h => he0 (by rw [h]; rfl)) hv0'.1 I ⟨hI1, hI2⟩ ((hI3 _).trans hΔ)
    (fun x x' w w' => ?_) ⟨c⁻¹ • J.toContinuousLinearMap, fun x => ?_, fun g y => ?_⟩⟩
  · have hf₁ := GlobalTheory.T.invariant_inner_forms_proportional_weight_line p q M₁ σ.H F.H j₁ (F.ι ∘ₗ I ∘ₗ (TensorProduct.mk ℂ M₁.V M.V).flip w')
      (F.ι ∘ₗ I ∘ₗ (TensorProduct.mk ℂ M₁.V M.V).flip w)
      (GlobalTheory.RealPar.DerivedAdjoint.derived_adjoint p q T1 σ M₁ j₁ hHC.2.2)
      (fun Z x y => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, ← hI1]
        exact adj_fst F Z _ _) _ e0 he0w
      (fun y hy => by
        obtain ⟨a, ha⟩ := hline y hy
        exact ⟨a * c⁻¹, by rw [ha, mul_smul, ← hve]⟩) hg1 he01 x' x
    simp only [LinearMap.comp_apply (f := F.ι), LinearMap.comp_apply (f := I), LinearMap.flip_apply,
      TensorProduct.mk_apply, hI4, hf₂] at hf₁
    refine hf₁.trans ?_
    rw [inner_self_eq_norm_sq_to_K, mul_right_comm]
    push_cast
    rfl
  · change c⁻¹ • J (j₁ x) = F.ι (I (x ⊗ₜ v0))
    rw [hI3, hJ, LinearMap.smul_apply, map_smul]
    rfl
  · change F.π (g, 1) (c⁻¹ • J y) = c⁻¹ • J (σ.π g y)
    rw [map_smul, hG]
    rfl
end GlobalTheory.HarmModule
