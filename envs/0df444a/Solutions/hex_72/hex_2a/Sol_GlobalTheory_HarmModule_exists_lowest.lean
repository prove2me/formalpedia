-- Prove2me | solution 1 for GlobalTheory.HarmModule.exists_lowest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:42:22.957455+00:00
-- url     : https://prove2.me/submissions/e4fa304e-8dc3-4358-a61e-da591435928e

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
import Theorems.hex_6e.hex_da.Thm_GlobalTheory_HarmModule_genSub_le
import Theorems.hex_5b.hex_20.Thm_GlobalTheory_HarmModule_subset_genSub
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_HarmModule_genSub_stable
import Theorems.hex_2a.hex_0d.Thm_GlobalTheory_HarmModule_cyclic
import Theorems.hex_5f.hex_89.Thm_GlobalTheory_HarmModule_exists_cyclic_sub
import Theorems.hex_1d.hex_f0.Thm_GlobalTheory_HarmModule_adj_fst
import Theorems.hex_7f.hex_0a.Thm_GlobalTheory_HarmModule_wt_iff
import Theorems.hex_f3.hex_6e.Thm_GlobalTheory_HarmModule_zero_iff
import Theorems.hex_1f.hex_7e.Thm_GlobalTheory_HarmModule_hw_iff
import Theorems.hex_0a.hex_07.Thm_GlobalTheory_HarmModule_rkExt_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_d0.hex_f7.Thm_GlobalTheory_FockUniq_genSub_le
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_FockUniq_genSub_stable
import Theorems.hex_a0.hex_57.Thm_GlobalTheory_FockUniq_subset_genSub
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_34.hex_3f.Thm_GlobalTheory_LowestCone_mem_hw
import Theorems.hex_66.hex_07.Thm_GlobalTheory_T_casimir_scalar_on_module_generated_killedByLower
import Theorems.hex_ea.hex_86.Thm_GlobalTheory_T_centredHarishChandraParameter_isParam_blattner
import Theorems.hex_52.hex_c0.Thm_GlobalTheory_T_exists_highestWeight_vector_of_KStable
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_T_fockOperators_lie_representation_commute
import Theorems.hex_9e.hex_dd.Thm_GlobalTheory_T_harmonicMinorProductDelta_extremal_first_member
import Theorems.hex_bc.hex_03.Thm_GlobalTheory_T_harmonicMinorProductDelta_mem_highestWeight_second
import Theorems.hex_bd.hex_d1.Thm_GlobalTheory_T_harmonic_highestWeight_eq_lowestKTypeHighestWeight
import Theorems.hex_f4.hex_c5.Thm_GlobalTheory_T_isKilledByLowerNilradical_act_blockDiagonal
import Theorems.hex_47.hex_96.Thm_GlobalTheory_T_kTypes_unitary_lowestWeight_in_cone
import Theorems.hex_a6.hex_8e.Thm_GlobalTheory_T_lowestKType_of_irreducible_generated_module
import Theorems.hex_29.hex_6d.Thm_GlobalTheory_T_normSq_centredHarishChandraParameter_sub_rhoSq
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
variable {n : ℕ} {T0 : GrpData (p * n + q * 0) (p * 0 + q * n)} {T1 : GrpData p q} {T2 : GrpData n 0}
namespace GlobalTheory.HarmModule
theorem _root_.solution (F : FockData T0 T1 T2) (hn : p + q < n) (ap : Fin p → ℕ) (am : Fin q → ℕ)
    (hap : Antitone ap) (ham : Antitone am) (hap1 : ∀ i, 1 ≤ ap i) (ham1 : ∀ i, 1 ≤ am i) :
    ∃ (M : GKMod p q) (i : M.V →ₗ[ℂ] Pol p q n 0) (v : M.V) (W : Submodule ℂ M.V), Function.Injective i ∧
      i v = delta hn ap am ∧ (∀ Z x, i (M.act Z x) = fockAct1 p q n 0 Z (i x)) ∧ v ∈ W ∧ v ≠ 0 ∧
      v ∈ wtSub M.act (wtExt n ap am) ∧ (∀ x ∈ wtSub M.act (wtExt n ap am), ∃ c : ℂ, x = c • v) ∧
      IsLowestType M (wtK n ap am) W ∧ Module.finrank ℂ ↥(hwSub M.act (wtK n ap am)) = 1 ∧
      (∀ x, casimir M.act x = (((normSq (hcParam n ap am) - rhoSq (p + q) : ℚ)) : ℂ) • x) ∧
      ConeTypes M (hcParam n ap am) ∧
      ∃ N : ℕ → Submodule ℂ M.V, (∀ m, FiniteDimensional ℂ (N m)) ∧ (⨆ m, N m) = ⊤ ∧ ∀ m : ℕ, ∀ x ∈ N m,
        ∑ a : Fin p, M.act (Eab (Sum.inl a) (Sum.inl a)) x =
          (((∑ a : Fin p, wtK n ap am (Sum.inl a) : ℚ) : ℂ) + m) • x := by
  obtain ⟨M, i, v, hi, hv, he, hgen⟩ := exists_cyclic_sub (polFst p q n 0) (delta hn ap am)
  have hΔ2 := GlobalTheory.T.harmonicMinorProductDelta_mem_highestWeight_second p q n hn ap am hap ham
  obtain ⟨hΔ0, hΔw, hΔa, hΔb, hΔk⟩ := GlobalTheory.T.harmonicMinorProductDelta_extremal_first_member p q n hn ap am hap ham
  have hv0 : v ≠ 0 := fun h => hΔ0 (by rw [← hv, h, map_zero])
  have hvw : v ∈ wtSub M.act (wtExt n ap am) := (wt_iff hi he).2 (hv ▸ hΔw)
  have hE : Function.Injective (F.ι ∘ₗ i) := F.ι_inj.comp hi
  have hadj : ∀ Z x y, inner ℂ ((F.ι ∘ₗ i) (M.act Z x)) ((F.ι ∘ₗ i) y) =
      inner ℂ ((F.ι ∘ₗ i) x) ((F.ι ∘ₗ i) (M.act (adjZ Z) y)) :=
    fun Z x y => by simpa only [LinearMap.comp_apply, he] using adj_fst F Z (i x) (i y)
  have hvk : KilledByLower M.act v := fun a b => (zero_iff hi he).2 (hv ▸ hΔk a b)
  obtain ⟨hirr, hline, W, hW1, hW2, hW3, hW4, hW5⟩ := cyclic M F.H (F.ι ∘ₗ i) hE hadj
    (rkExt p q) rkExt_inj _ v hv0 hvw (by
      rintro (a | a) (b | b) h <;> simp only [rkExt, Sum.elim_inl, Sum.elim_inr] at h
      · exact (zero_iff hi he).2 (hv ▸ hΔa a b (by omega))
      · have := b.rev.2; omega
      · exact hvk b a
      · exact (zero_iff hi he).2 (hv ▸ hΔb b a (Fin.rev_lt_rev.1 h))) hgen
  have hWk : ∀ e ∈ W, KilledByLower M.act e := by
    let K : Submodule ℂ M.V := ⨅ a, ⨅ b, LinearMap.ker (M.act (Eab (Sum.inr b) (Sum.inl a)))
    have hK : ∀ x, x ∈ K ↔ KilledByLower M.act x := fun x => by
      simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, KilledByLower]
    exact fun e h => (hK e).1 (hW5 K ((hK v).2 hvk)
      (fun Z hZ x hx => (hK _).2 (GlobalTheory.T.isKilledByLowerNilradical_act_blockDiagonal p q M.V M.act M.lie Z hZ x ((hK x).1 hx))) h)
  have hcomm : ∀ Y Z (P : Pol p q n 0), fockAct2 p q n 0 Z (fockAct1 p q n 0 Y P) =
      fockAct1 p q n 0 Y (fockAct2 p q n 0 Z P) := fun Y Z P =>
    (LinearMap.congr_fun ((GlobalTheory.T.fockOperators_lie_representation_commute p q n 0).2.2.2 Y Z) P).symm
  have hW2' : ∀ e ∈ W, i e ∈ hwSub (fockAct2 p q n 0) (wtH n ap am) := fun e h =>
    hW5 ((hwSub (fockAct2 p q n 0) (wtH n ap am)).comap i) (by simpa [hv] using hΔ2) (fun Z _ x hx => by
      have hx' := GlobalTheory.TensorHW.mem_hw.1 (Submodule.mem_comap.1 hx)
      refine Submodule.mem_comap.2 (GlobalTheory.TensorHW.mem_hw.2 ⟨fun a => ?_, fun a b hab => ?_⟩)
      · rw [he]
        exact (hcomm _ _ _).trans (by rw [hx'.1 a, map_smul])
      · rw [he]
        exact (hcomm _ _ _).trans (by rw [hx'.2 a b hab, map_zero])) h
  obtain ⟨μ, e, heW, he0, heh⟩ := GlobalTheory.T.exists_highestWeight_vector_of_KStable p q M W hW2 hW3 fun h => hv0 (by simpa [h] using hW1)
  have hμ : μ = wtK n ap am := GlobalTheory.T.harmonic_highestWeight_eq_lowestKTypeHighestWeight p q n hn ap am μ (i e)
    ⟨(map_ne_zero_iff i hi).2 he0, (hw_iff hi he).1 heh⟩ (hW2' e heW)
    fun a b => (zero_iff hi he).1 (hWk e heW a b)
  subst hμ
  have hgW : genSub M.act (W : Set M.V) = ⊤ :=
    eq_top_iff.2 (hgen ▸ genSub_le (by simpa using subset_genSub _ hW1) (genSub_stable _))
  have hge : genSub M.act {e} = ⊤ := (hirr.2 _ (genSub_stable _)).resolve_left fun h =>
    he0 (by simpa [h] using subset_genSub (act := M.act) {e} rfl)
  obtain ⟨hlow, hone, hN⟩ := GlobalTheory.T.lowestKType_of_irreducible_generated_module p q M _ W hirr hW2 hW3 hW4 ⟨e, heW, he0, heh⟩ hWk hgW
  obtain ⟨-, hbl, hlt⟩ := GlobalTheory.T.centredHarishChandraParameter_isParam_blattner p q n hn ap am hap ham hap1 ham1
  refine ⟨M, i, v, W, hi, hv, he, hW1, hv0, hvw, hline, hlow, hone, fun x => ?_, fun ν u hu => ?_, hN⟩
  · rw [GlobalTheory.T.normSq_centredHarishChandraParameter_sub_rhoSq p q n ap am]
    exact GlobalTheory.T.casimir_scalar_on_module_generated_killedByLower p q M.V M.act M.lie _ e heh (hWk e heW) hge x
  · obtain ⟨m, hm1, hm2⟩ := GlobalTheory.T.kTypes_unitary_lowestWeight_in_cone p q M F.H _ hE hadj _ e heh (hWk e heW) hge ν u hu
    refine ⟨m, fun a b hab => ?_, hbl ▸ hm2⟩
    obtain ⟨a', b', rfl, rfl⟩ := hm1 a b hab
    exact hlt a' b'
end GlobalTheory.HarmModule
