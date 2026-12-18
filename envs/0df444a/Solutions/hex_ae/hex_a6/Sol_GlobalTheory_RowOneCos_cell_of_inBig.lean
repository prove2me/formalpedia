-- Prove2me | solution 1 for GlobalTheory.RowOneCos.cell_of_inBig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:23:07.095922+00:00
-- url     : https://prove2.me/submissions/44646a92-53c2-4775-8916-83ddac2887eb

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InBigFb
import Definitions.hex_d1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowLatticesGoodPositionLargeDepthStatement
import Definitions.hex_f1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedVacuaDifferByTwistValuesLargeDepthStatement
import Definitions.hex_13.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunctionFockVectorDownwardArrow
import Definitions.hex_26.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleTensorComponentIdempotentSumAddConjEqOne
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepFockVectorSphericalOffS
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CarriesLatticeCompletionOfTrivialAtPlaces
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_28.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlacesIffPlaceSetProd
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovesLocalSuppIff
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelStepVectorEqHeisenbergCombinationVacuum
import Definitions.hex_03.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFrameFinitePartMulOfCarriesLattice
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_34.hex_42.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NonemptyOffDatOfTrueD
import Definitions.hex_de.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleCosetOffTwistPlacesLargeDepth
import Theorems.hex_06.hex_08.Thm_GlobalTheory_RowOneCos_cell_eq
import Theorems.hex_6e.hex_13.Thm_GlobalTheory_RowOneCos_moves_all_of_inK
import Theorems.hex_b0.hex_f7.Thm_GlobalTheory_RowOneCos_suppAt_of_grpAt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_7b.hex_ed.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_cell_eq
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_9d.hex_77.Thm_Formalism_LT_LTL_Near_of_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_27.hex_1d.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_of_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_34.hex_97.Thm_GlobalTheory_Chain_FockTDec_mul_mem
import Theorems.hex_9a.hex_29.Thm_GlobalTheory_CoefSpace_Conj_conj_mem
import Theorems.hex_e3.hex_42.Thm_GlobalTheory_Core_Mi_FrameMove_hat_iff_of_moves
import Theorems.hex_26.hex_e2.Thm_GlobalTheory_Core_Mi_FrameMove_mulVec_mem_ideal
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_Dec_TauExt_conj_mem
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Dict_Pull_conj_mem
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_b1.hex_3d.Thm_GlobalTheory_FinPl_OffInh_mem_GinfC_of_all
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_FinPl_SetCut_grpAt_le_grpOff
import Theorems.hex_1f.hex_89.Thm_GlobalTheory_FinPl_SetCut_mem_grpOff_iff_parts
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_15.Thm_GlobalTheory_GLGen_conj_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_bc.hex_b9.Thm_GlobalTheory_GardingVec_conj_mem
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_81.hex_34.Thm_GlobalTheory_HeisCoord_conj_mem
import Theorems.hex_af.hex_78.Thm_GlobalTheory_HkB_LocSplit_conj_mem
import Theorems.hex_7e.hex_d7.Thm_GlobalTheory_HolDict_ModelRep_conj_mem
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_JointHarm_MultiOp_conj_mem
import Theorems.hex_b4.hex_3e.Thm_GlobalTheory_JointHarm_Sph_mul_mem
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_LFun_InertChart_conj_mem
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b1.hex_a8.Thm_GlobalTheory_LvT_Shared_of_eq
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_45.hex_0f.Thm_GlobalTheory_Mem_Col2_IdxEx_conj_mem
import Theorems.hex_31.hex_91.Thm_GlobalTheory_MixPer_Decomp_conj_mem
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_c5.hex_24.Thm_GlobalTheory_PointAtPlaceHom_comm_of_mem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cd.hex_5f.Thm_GlobalTheory_RealPar_IsFrame_conj_mem
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_RootEx_Radical_conj_mem
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_16.hex_3b.Thm_GlobalTheory_SourceOperatorLemmas_conj_mem
import Theorems.hex_f6.hex_b0.Thm_GlobalTheory_SphPar_FrobFam_eq
import Theorems.hex_7b.hex_8e.Thm_GlobalTheory_SphPar_IsPar_eq
import Theorems.hex_a3.hex_fa.Thm_GlobalTheory_SphPar_ParGL_eq
import Theorems.hex_d7.hex_7d.Thm_GlobalTheory_SphPar_ParU_eq
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b3.hex_03.Thm_GlobalTheory_T_adelicPoint_components_atPlaces_lattices_vacua
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_60.hex_f6.Thm_GlobalTheory_TrueChars_conj_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowOneCos
open GlobalTheory.FinPl (Lat idAt idOff grpAt grpOff latV InK Moves Vac InBig Tame UnrAt SplitCore)
open GlobalTheory.Core.Mi.FrameMove (mulVec_mem_ideal hat_iff_of_moves)
variable {D : D7}
variable {e : AE D} {Z : Finset (Pl D.host.E)} {P : GlobalTheory.FinPl.Pl D → Prop}
namespace GlobalTheory.RowOneCos
theorem _root_.solution (he : IsIdemSum e Z) (hP : ∀ v, P v ↔ ∀ w ∈ Z, w.under (𝓞 D.host.F) ≠ v) {V : HSp D} {Λ N : Lat V}
    (hN : IsSelfDualC V N) {R : Subgroup (GA D V)} {b h : GA D V} (hb : b ∈ GfC V) (hm : Moves V b Λ N fun _ => True)
    (hh : InBig V R N P (h * b⁻¹)) :
    ∃ r ∈ R, ∃ a ∈ GinfC V, ∃ x, SuppAt e V x ∧ ∃ k ∈ GfC V,
      (∀ z, z ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ ↔ (Lev.finE V k).val *ᵥ z ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) ∧ h = r * a * (b * x) * k := by
  obtain ⟨r, hr, -, g, hg, κ, hκ, eq⟩ := hh
  have hg' : b⁻¹ * g * b ∈ grpOff V P := by
    have := (MonoidHom.normal_ker _).conj_mem g hg b⁻¹
    rwa [inv_inv] at this
  obtain ⟨x, hx, y, hy, exy⟩ := ((GlobalTheory.T.adelicPoint_components_atPlaces_lattices_vacua D fun v => ¬ P v).2 V).1 (b⁻¹ * g * b)
  have hy' : y ∈ grpOff V P := by
    have e1 : y = x⁻¹ * (b⁻¹ * g * b) := by rw [exy, inv_mul_cancel_left]
    rw [e1]
    exact mul_mem (inv_mem (GlobalTheory.FinPl.SetCut.grpAt_le_grpOff V _ P (fun _ hp => hp) hx)) hg'
  have hyi : y ∈ GinfC V := by
    refine GlobalTheory.FinPl.OffInh.mem_GinfC_of_all (P := fun _ => True) (fun _ => trivial)
      ((GlobalTheory.FinPl.SetCut.mem_grpOff_iff_parts V _ y).2 fun i j w _ => ?_)
    by_cases hw : P w
    · exact (GlobalTheory.FinPl.SetCut.mem_grpOff_iff_parts V _ y).1 hy' i j w hw
    · exact (GlobalTheory.FinPl.SetCut.mem_grpOff_iff_parts V _ y).1 hy i j w hw
  have hbx : b * x ∈ GfC V := mul_mem hb (GlobalTheory.FinPl.SetCut.grpAt_le_GfC V _ hx)
  refine ⟨r, hr, y, hyi, x, suppAt_of_grpAt he hP hx, b⁻¹ * κ * b,
    mul_mem (mul_mem (inv_mem hb) (GlobalTheory.FinPl.SetCut.grpAt_le_GfC V _ hκ.1)) hb, fun z => ?_, ?_⟩
  · have e1 : (Lev.finE V b).val *ᵥ ((Lev.finE V (b⁻¹ * κ * b)).val *ᵥ z) = (Lev.finE V κ).val *ᵥ ((Lev.finE V b).val *ᵥ z) := by
      have e0 : Lev.finE V b * Lev.finE V (b⁻¹ * κ * b) = Lev.finE V κ * Lev.finE V b := by
        rw [← MonoidHom.map_mul, ← MonoidHom.map_mul, ← mul_assoc, mul_inv_cancel_left]
      generalize Lev.finE V (b⁻¹ * κ * b) = c at e0
      generalize Lev.finE V b = b₁ at e0
      generalize Lev.finE V κ = κ₁ at e0
      exact (Matrix.mulVec_mulVec z b₁.val c.val).trans ((congrArg (fun u : GL _ _ => u.val *ᵥ z) e0).trans
        (Matrix.mulVec_mulVec z κ₁.val b₁.val).symm)
    refine (hat_iff_of_moves V b Λ N hm z).trans ((hat_iff_of_moves V κ N N (moves_all_of_inK hN hκ) _).trans ?_)
    exact (Iff.of_eq (congrArg (fun u => u ∈ Formalism.L2.Herm.hatL (F := D.host.F) N) e1.symm)).trans
      (hat_iff_of_moves V b Λ N hm _).symm
  · have hc : y * (b * x) = b * x * y := GlobalTheory.PointAtPlaceHom.comm_of_mem V hyi hbx
    exact cell_eq eq exy hc
end GlobalTheory.RowOneCos
