-- Prove2me | solution 1 for GlobalTheory.QLastCore.comb_vac_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:07.061145+00:00
-- url     : https://prove2.me/submissions/e0a7196d-3622-430f-9208-9fe274c55308

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceLastTwoStepsStatement
import Definitions.hex_27.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSupportedSubgroupOfSuppAtSplitPlaceMemStatement
import Definitions.hex_4f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIdAtOfSupp
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_e1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatum
import Definitions.hex_42.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelExistsForContinuous
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsAllTwistPlaces
import Theorems.hex_e2.hex_71.Thm_GlobalTheory_QLastCore_symplO_eq_zero_of_disj
import Theorems.hex_b6.hex_89.Thm_GlobalTheory_QLastCore_mx_inf
import Theorems.hex_4e.hex_7b.Thm_GlobalTheory_QLastCore_latO_mx
import Theorems.hex_b0.hex_f1.Thm_GlobalTheory_QLastCore_latO_mono
import Theorems.hex_bf.hex_5c.Thm_GlobalTheory_QLastCore_heisO_comm_of
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_21.hex_13.Thm_Formalism_L2_SG_Pf_RedConj0Pf_comb
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_BoxSlice_main
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CardQuotientPow_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Count_PerpStep_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_DeterminantSimpLemma_main
import Theorems.hex_ff.hex_24.Thm_GlobalTheory_DisjComb_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_FJZero_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_fb.hex_ea.Thm_GlobalTheory_FrameGlob_main
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_FramedForms_main
import Theorems.hex_f5.hex_0a.Thm_GlobalTheory_GSuppComb_latO_mono
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_48.hex_f1.Thm_GlobalTheory_HeisComb_heisO_finset_sum
import Theorems.hex_3a.hex_33.Thm_GlobalTheory_HeisComb_main
import Theorems.hex_8e.hex_ec.Thm_GlobalTheory_HeisTarget_main
import Theorems.hex_28.hex_58.Thm_GlobalTheory_HermitianCauchySchwarz_main
import Theorems.hex_67.hex_1d.Thm_GlobalTheory_HermitianFormFacts_main
import Theorems.hex_56.hex_79.Thm_GlobalTheory_HolDict_Chart_main
import Theorems.hex_55.hex_95.Thm_GlobalTheory_HolDict_LieAct_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_KeyLemmaTwo_main
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_LastRed_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_e7.hex_20.Thm_GlobalTheory_LemmaTwoFortyThirteen_main
import Theorems.hex_11.hex_06.Thm_GlobalTheory_LevelComb_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_80.hex_45.Thm_GlobalTheory_LeviScalar_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_PlaceTensor_latO_mono
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_61.hex_c0.Thm_GlobalTheory_ProdLocInv_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_ea.hex_59.Thm_GlobalTheory_Proof_level_eq_parahoric_category_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_ca.hex_a2.Thm_GlobalTheory_QuotientCardinality_main
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_c0.hex_6d.Thm_GlobalTheory_SliceModelT_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_11.hex_f3.Thm_GlobalTheory_SmulMemOfMemSpan_main
import Theorems.hex_e8.hex_03.Thm_GlobalTheory_SuperposSmooth_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_1a.hex_44.Thm_GlobalTheory_TowerRestrictScalar_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_9f.hex_56.Thm_GlobalTheory_WMove_main
import Theorems.hex_d0.hex_01.Thm_GlobalTheory_WeilSliceUnit_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_10.hex_13.Thm_PI_CMT_main
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_7d.hex_88.Thm_PI_SplitIntLoc_Proof_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_6e.hex_90.Thm_UpperTheory_Reformulated_B_ExistsCoprimeMulDvdPow_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QLastCore
namespace GlobalTheory.QLastCore
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (LS : GlobalTheory.FinPl.Lat S) (LT : GlobalTheory.FinPl.Lat T) (P : GlobalTheory.FinPl.Pl D → Prop) (p : GlobalTheory.FinPl.Pl D), P p → IsStdChar D ψ (-1) → ∀ (e : WO S T →₀ ℂ) (f : WO S T → ℂ), (∀ u ∈ e.support, GlobalTheory.FinPl.MxAt (· ≠ p) u) → GlobalTheory.FinPl.Vac ψ S T LS LT P f → GlobalTheory.FinPl.Vac ψ S T LS LT (· = p) (comb ψ S T e f) := by
  intro D ψ S T LS LT P p hP hstd e f he hf
  have hdisj1 : ∀ x : GlobalTheory.FinPl.Pl D, x = p → ¬ x ≠ p := fun x hx h => h hx
  have hdisj2 : ∀ x : GlobalTheory.FinPl.Pl D, x ≠ p → ¬ x = p := fun x hx h => hx h
  have hcomm : ∀ u, GlobalTheory.FinPl.MxAt (· = p) u → heisO ψ S T u (comb ψ S T e f) = comb ψ S T e (heisO ψ S T u f) := by
    intro u hu
    unfold comb
    rw [GlobalTheory.HeisComb.heisO_finset_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [heisO_comm_of ψ (symplO_eq_zero_of_disj D S T _ _ hdisj1 u x hu (he x hx)) (symplO_eq_zero_of_disj D S T _ _ hdisj2 x u (he x hx) hu)]
  have hmono : latO S T (LS : Set _) (LT : Set _) (· = p) ≤ latO S T (LS : Set _) (LT : Set _) P :=
    latO_mono fun x (hx : x = p) => hx ▸ hP
  refine ⟨(GlobalTheory.HeisComb.main D ψ S T).2.2.1 e f hf.1 (fun u hu => mx_inf (he u hu)) hstd, ?_, ?_⟩
  · intro u hu
    have h2u : 2 • u ∈ latO S T (LS : Set _) (LT : Set _) (· = p) := nsmul_mem hu 2
    rw [hcomm _ (latO_mx h2u), hf.2.1 _ (hmono hu)]
  · intro e' he' u hu hhalf
    rw [hcomm _ (latO_mx hu), hf.2.2 e' he' u (hmono hu) hhalf]
end GlobalTheory.QLastCore
