-- Prove2me | solution 1 for UpperTheory.Gal.InertialTypesAlt.L.inflMatch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T04:30:42.259194+00:00
-- url     : https://prove2.me/submissions/e96dae84-42f9-45b8-b6ee-2022c75cebe8

import Mathlib
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobeniusTwistedHilbertNinetyAlt
import Definitions.hex_51.hex_29.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_RedNorm
import Definitions.hex_3f.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_GoodDelta
import Definitions.hex_5f.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_LatDesc
import Definitions.hex_a5.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_OrbTransfer
import Definitions.hex_c5.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_Derive
import Definitions.hex_09.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MemTwCentConj
import Definitions.hex_cc.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobFacts
import Definitions.hex_63.hex_03.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_InflFacts
import Definitions.hex_f0.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NormInj
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbIdEqZeroOfForall
import Definitions.hex_aa.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_InflMatch
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_b4.hex_66.Thm_Formalism_L2_SG_Pf_NcVal_TrW_mul_mem
import Theorems.hex_41.hex_26.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_mul_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_ad.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a4.hex_7e.Thm_GlobalTheory_DZA_OrbSupp_exists_conj_ne_zero
import Theorems.hex_43.hex_1f.Thm_GlobalTheory_DZA_OrbSupp_twOrb_eq_zero_of_forall
import Theorems.hex_ce.hex_57.Thm_GlobalTheory_DZA_OrbSupp_twOrb_id_eq_zero_of_forall
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_ea.hex_ca.Thm_GlobalTheory_FiniteCoverGrowth_separable_map
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_LBC_galAct_incl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_07.hex_20.Thm_GlobalTheory_LocDict_Lifts_eq
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fd.hex_8f.Thm_GlobalTheory_RayZeta_IsRayValue_eq
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_03.hex_6a.Thm_GlobalTheory_TwOrbConj_summand_rep
import Theorems.hex_bd.hex_43.Thm_GlobalTheory_TwOrbConj_summand_twist
import Theorems.hex_f9.hex_c8.Thm_GlobalTheory_TwOrbConj_twOrb_eq
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_fe.hex_c6.Thm_PI_ScRefExists_ApP_inv_mem
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_67.hex_8f.Thm_UpperTheory_ConvolutionTheory_Loc_normInj
import Theorems.hex_f4.hex_0d.Thm_UpperTheory_Gal_InertialTypesAlt_L_derive
import Theorems.hex_fb.hex_b3.Thm_UpperTheory_Gal_InertialTypesAlt_L_dict
import Theorems.hex_fb.hex_fe.Thm_UpperTheory_Gal_InertialTypesAlt_L_frobFacts
import Theorems.hex_e9.hex_cc.Thm_UpperTheory_Gal_InertialTypesAlt_L_goodDelta
import Theorems.hex_83.hex_6b.Thm_UpperTheory_Gal_InertialTypesAlt_L_inflFacts
import Theorems.hex_51.hex_28.Thm_UpperTheory_Gal_InertialTypesAlt_L_latDesc
import Theorems.hex_af.hex_cc.Thm_UpperTheory_Gal_InertialTypesAlt_L_orbTransfer
import Theorems.hex_7a.hex_86.Thm_UpperTheory_Gal_InertialTypesAlt_L_redNorm
import Theorems.hex_0f.hex_06.Thm_UpperTheory_V_Z_Tf_Orb_inclClosed_holds
import Theorems.hex_bf.hex_49.Thm_UpperTheory_V_Z_Tf_Orb_twCent
import Theorems.hex_c3.hex_e5.Thm_UpperTheory_V_Z_Tf_Orb_twCentImg_holds
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LBC.galAct_incl


section
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.DZA GlobalTheory.LBC
open scoped Classical
namespace UpperTheory.Gal.InertialTypesAlt.L
private theorem twOrb_twConj' {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (θ : G →* G)
    (K : Subgroup G) (δ g : G) (f : G → ℂ) :
    GlobalTheory.BCT.twOrb θ K (g⁻¹ * δ * θ g) f = GlobalTheory.BCT.twOrb θ K δ f := by
  rw [GlobalTheory.TwOrbConj.twOrb_eq, GlobalTheory.TwOrbConj.twOrb_eq,
    ← finsum_comp_equiv (GlobalTheory.TwOrbConj.dcEquiv θ K δ g)
      (f := fun x => GlobalTheory.TwOrbConj.summand θ K δ f (Quotient.out x))]
  refine finsum_congr fun q => ?_
  rw [GlobalTheory.TwOrbConj.summand_twist]
  have h : DoubleCoset.mk (GlobalTheory.BCT.twCent θ δ) K (g * Quotient.out q) =
      DoubleCoset.mk (GlobalTheory.BCT.twCent θ δ) K (Quotient.out (GlobalTheory.TwOrbConj.dcEquiv θ K δ g q)) := by
    rw [DoubleCoset.out_eq']
    rfl
  obtain ⟨t, ht, k, hk, he⟩ := (DoubleCoset.eq _ _ _ _).1 h
  show _ = GlobalTheory.TwOrbConj.summand θ K δ f (Quotient.out (GlobalTheory.TwOrbConj.dcEquiv θ K δ g q))
  rw [he, GlobalTheory.TwOrbConj.summand_rep θ K δ f _ ht hk]
end UpperTheory.Gal.InertialTypesAlt.L
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.DZA GlobalTheory.LBC
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt UpperTheory.Gal.InertialTypesAlt.L
namespace UpperTheory.Gal.InertialTypesAlt.L
theorem _root_.solution : GlobalTheory.DZA.InflMatching := by
  unfold GlobalTheory.DZA.InflMatching
  intro k K _ _ _ _ _ _ _ _ _ hcont hchar F F' _ _ _ _ _ hdeg rk rK hk hK hinc s sb hgal hfrob n fb hfb
  have hres : IsRes rk rK s sb := ⟨hdeg, hk, hK, hinc, hgal, hfrob⟩
  obtain ⟨hVE, hFD, hGal⟩ := derive k K hcont F F' rk rK s sb hres
  have hgen := (frobFacts k K F F' rk rK s sb hres).1
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := redNorm k K F F' rk rK s sb hres n
  obtain ⟨hval, hinvφ⟩ := hR5 fb hfb
  obtain ⟨-, -, -, -, -, hIK⟩ := inflFacts K F' rK hK n
  obtain ⟨-, -, -, -, -, hIk⟩ := inflFacts k F rk hk n
  have suppK : ∀ x : GL (Fin n) K, infl rK (normLift sb fb) x ≠ 0 → x ∈ KO K n :=
    fun x hx => (hIK (normLift sb fb)).2.2 x hx
  have suppk : ∀ x : GL (Fin n) k, infl rk fb x ≠ 0 → x ∈ KO k n :=
    fun x hx => (hIk fb).2.2 x hx
  obtain ⟨hgalAct, hnorm, hcent, hcentr, -, hD6⟩ := dict k K s hgen n
  have hIntF : ∀ (γ x : GL (Fin n) k), infl rk fb (x⁻¹ * γ * x) ≠ 0 → IntEl γ := by
    intro γ x hx
    have h1 := (hR1 _).2 (suppk _ hx)
    rw [map_mul, map_mul, map_inv] at h1
    exact hR4 γ (incl K n x) h1
  refine ⟨fun δ hsep γ hcp => ?_, fun γ _ hne => ?_⟩
  · have hreg : PositivityTheory.Rg.Tf.Loc.IsRegSemisimple γ := by
      have hs : (Polynomial.map (algebraMap k K) (γ : Matrix (Fin n) (Fin n) k).charpoly).Separable :=
        hcp ▸ hsep
      exact (Polynomial.separable_map _).1 hs
    have hnormOf : PositivityTheory.Rg.Tf.Loc.IsNormOf s δ γ :=
      hD6 δ γ hreg (by rw [← hnorm δ]; exact hcp)
    obtain ⟨h, hh⟩ := hnormOf
    by_cases hint : IntEl γ
    · obtain ⟨δ₀, hδ₀N, -, hδ₀K⟩ := goodDelta k K F F' rk rK s sb hres n γ hint
      have hN0 : PositivityTheory.Rg.Tf.Loc.IsNormOf s δ₀ γ :=
        ⟨1, by rw [← hnorm δ₀, hδ₀N, one_mul, inv_one, mul_one]; rfl⟩
      obtain ⟨y, hy⟩ := UpperTheory.ConvolutionTheory.Loc.normInj k K s hgen n γ hreg δ₀ δ hN0 ⟨h, hh⟩
      have e1 : δ = y⁻¹ * δ₀ * (galAct s n) y := by
        rw [hy, hgalAct]
        rfl
      rw [e1, twOrb_twConj']
      have hTC := (UpperTheory.V.Z.Tf.Orb.twCentImg_holds k K s hgen n δ₀ γ hreg
        (by rw [← hnorm δ₀, hδ₀N]; rfl)).2
      rw [hcent δ₀, hcentr γ] at hTC
      refine orbTransfer (GL (Fin n) K) (GL (Fin n) k) (incl K n)
        (by exact UpperTheory.V.Z.Tf.Orb.inclClosed_holds k K n) (galAct s n) (KO K n) (KO k n) hR1 δ₀ γ
        (by rw [hgalAct]; exact hTC) _ _ (fun κ hκ y => hinvφ κ hκ y) ?_ ?_ (fun h => galAct_incl s h)
      · intro x hx
        have hβ := suppK _ hx
        have hNβ := hR2 _ hβ
        rw [hR3, hδ₀N] at hNβ
        have h2 := hδ₀K x hNβ
        apply latDesc k K F F' rk rK s sb hres n x
        have e2 : x⁻¹ * (galAct s n) x = (x⁻¹ * δ₀ * x)⁻¹ * (x⁻¹ * δ₀ * (galAct s n) x) := by group
        rw [e2]
        exact mul_mem (inv_mem h2) hβ
      · intro h
        rw [galAct_incl]
        have eN : GlobalTheory.LBC.norm k s ((incl K n h)⁻¹ * δ₀ * incl K n h) = incl K n (h⁻¹ * γ * h) := by
          have e3 := hR3 δ₀ (incl K n h)
          rw [galAct_incl] at e3
          rw [e3, hδ₀N, map_mul, map_mul, map_inv]
        by_cases hm : (incl K n h)⁻¹ * δ₀ * incl K n h ∈ KO K n
        · exact hval _ hm _ eN
        · have h0 : infl rK (normLift sb fb) ((incl K n h)⁻¹ * δ₀ * incl K n h) = 0 := by
            by_contra hc
            exact hm (suppK _ hc)
          have h1 : infl rk fb (h⁻¹ * γ * h) = 0 := by
            by_contra hc
            have hx := (hR1 _).2 (suppk _ hc)
            rw [map_mul, map_mul, map_inv] at hx
            exact hm (hδ₀K _ hx)
          rw [h0, h1]
    · have hL : GlobalTheory.BCT.twOrb (galAct s n) (KO K n) δ (infl rK (normLift sb fb)) = 0 := by
        refine GlobalTheory.DZA.OrbSupp.twOrb_eq_zero_of_forall _ _ _ _ fun x => ?_
        by_contra hc
        apply hint
        have hNβ := hR2 _ (suppK _ hc)
        rw [hR3, hnorm δ, hh] at hNβ
        change x⁻¹ * (h * incl K n γ * h⁻¹) * x ∈ KO K n at hNβ
        apply hR4 γ (h⁻¹ * x)
        have e4 : (h⁻¹ * x)⁻¹ * incl K n γ * (h⁻¹ * x) = x⁻¹ * (h * incl K n γ * h⁻¹) * x := by group
        rw [e4]
        exact hNβ
      have hR : GlobalTheory.BCT.twOrb (MonoidHom.id (GL (Fin n) k)) (KO k n) γ (infl rk fb) = 0 :=
        GlobalTheory.DZA.OrbSupp.twOrb_id_eq_zero_of_forall _ _ _ fun x => by
          by_contra hc
          exact hint (hIntF γ x hc)
      rw [hL, hR]
  · obtain ⟨x, hx⟩ := GlobalTheory.DZA.OrbSupp.exists_conj_ne_zero _ _ _ hne
    obtain ⟨δ₀, hδ₀N, -, -⟩ := goodDelta k K F F' rk rK s sb hres n γ (hIntF γ x hx)
    refine ⟨δ₀, ?_⟩
    rw [hδ₀N]
    exact (Matrix.charpoly_map (γ : Matrix (Fin n) (Fin n) k) (algebraMap k K)).symm
end UpperTheory.Gal.InertialTypesAlt.L
