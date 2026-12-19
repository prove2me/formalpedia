-- Prove2me | solution 1 for UpperTheory.Gal.SV.galRS_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T03:22:36.724894+00:00
-- url     : https://prove2.me/submissions/cb1d61fd-738f-4ce6-8d5c-213e0c89f659

import Definitions.hex_6a.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SolvableEquivalenceOfBaseChange
import Definitions.hex_00.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PolarizedOfCyclicConjugates
import Definitions.hex_2f.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_DualBaseChangeOfFrobeniusChar
import Definitions.hex_87.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConjugatesAgree
import Definitions.hex_b6.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SatakePolarizationOfCuspidalTransfer
import Definitions.hex_48.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RealOld
import Definitions.hex_0f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsGalRepOfOfIso
import Definitions.hex_72.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RankTwoPatching_GaloisRepExistsTotallyRealGL2
import Definitions.hex_18.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RankTwoPatching_ExistsGaloisRepRankTwoOf
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b2.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_ratio
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_fc.hex_f8.Thm_Formalism_L2_Th1_E_Power_ratio
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_64.hex_34.Thm_GlobalTheory_AboveL_SatMatch_wdOf_eq
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_fa.hex_c2.Thm_GlobalTheory_CMVal_ValEx_continuous_val
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_a8.hex_c9.Thm_GlobalTheory_ConjGal_wdAt_conj
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_DRFil_crys
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_fd.hex_1a.Thm_GlobalTheory_EX_Pt_Same_weights
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_3f.hex_8b.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_wdOf_eq
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_a0.hex_86.Thm_GlobalTheory_HCParam_Transposable_comp
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_be.hex_7a.Thm_GlobalTheory_PtCore_PtFam_frob
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_T_padicHodgeProperties_conj_invariant
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_1f.hex_1f.Thm_GlobalTheory_TripleLocal_IsAttachedAway_frob
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c0.hex_0b.Thm_GlobalTheory_WeilDeligne_IsWDOf_of_conj
import Theorems.hex_49.hex_d0.Thm_GlobalTheory_WeilDeligne_isWDOf_wdOf
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_e8.hex_48.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_val
import Theorems.hex_57.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MatrixSubsetMeasurability_continuous_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_dd.hex_11.Thm_UpperTheory_GalN_V_WDN_of_conj
import Theorems.hex_c7.hex_24.Thm_UpperTheory_V_Af_ExLib_isPstAt_conj
import Theorems.hex_fd.hex_d9.Thm_UpperTheory_V_Af_ExLib_wdAt_conj
import Theorems.hex_c6.hex_50.Thm_UpperTheory_V_Af_FrobEig_of_iso
import Theorems.hex_ea.hex_93.Thm_UpperTheory_V_Af_IsDiagOn_of_iso
import Theorems.hex_ed.hex_5b.Thm_UpperTheory_V_Af_IsFlagOn_of_iso
import Theorems.hex_f8.hex_cb.Thm_UpperTheory_V_Af_LevelAt_of_iso
import Theorems.hex_0f.hex_19.Thm_UpperTheory_V_Af_LevelAway_of_iso
import Theorems.hex_de.hex_f9.Thm_UpperTheory_V_Af_Level_of_iso
import Theorems.hex_d7.hex_b5.Thm_UpperTheory_V_Af_PotCrysAt_of_iso
import Theorems.hex_e4.hex_fd.Thm_UpperTheory_V_Af_continuous_of_iso
import Theorems.hex_6e.hex_f2.Thm_UpperTheory_V_Z_Win_WDT_of_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published
open UpperTheory.Zero.LLC UpperTheory.V.Z.Win
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.SV
namespace UpperTheory.Gal.SV
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} {n : ℕ} {π : TR.CuspSub F n}
    {r r' : G F Ω →* GL (Fin n) (Qbar l)} {wt : ℤ} {HT : (F →+* Qbar l) → Multiset ℤ} (H : IsGalRS π ι r wt HT)
    (hs : IsSSRep r') (hi : RepIso r r') : IsGalRS π ι r' wt HT := by
  obtain ⟨p, hp⟩ := id hi
  have hp' : ∀ s, p * r s = r' s * p := fun s => by rw [hp, inv_mul_cancel_right]
  have ew : ∀ (w : HeightOneSpectrum (𝓞 F)) (hw : ((l : ℕ) : 𝓞 F) ∉ w.asIdeal) (A : ValuationSubring Ω) (h : IsPlaceOver A w),
      wdOf h hw ι r' = wdOf h hw ι r := fun w hw A h =>
    ((isWDOf_wdOf (h := h) hw ι (Units.continuous_val.comp H.cont)).of_conj hw p fun g => hp' _).wdOf_eq hw
  have hc : ∀ (A : ValuationSubring Ω) (g : ↥(Dec (F := F) A)), r'.comp (Dec (F := F) A).subtype g =
      p * r.comp (Dec (F := F) A).subtype g * p⁻¹ := fun A g => hp g
  refine ⟨continuous_of_iso H.cont hi, hs, H.plain, fun w σ hσ hP => ⟨fun A h rc hrc => ⟨fun hl => ?_, fun O _ _ _ Bw hj g => ?_⟩,
    fun A h O _ _ _ Bw hj => ?_⟩, fun w hw B hB => (H.frob w hw B hB).of_iso hi,
    fun w hw A h m => ew w hw A h ▸ H.ratio w hw A h m, H.weights, H.weights_sym, fun w A h O _ _ _ Bw hj σ hσ hS => ?_⟩
  · exact (((H.loc w σ hσ hP).1 A h rc hrc).1 hl).of_conj hl p fun g => hp' _
  · obtain ⟨a1, a2⟩ := ((H.loc w σ hσ hP).1 A h rc hrc).2 O Bw hj g
    exact ⟨ExLib.isPstAt_conj (Loc.PP l) Bw p (hc A) a1, ExLib.wdAt_conj (Loc.PP l) ι Bw h hj p (hc A) ▸ a2⟩
  · obtain ⟨k1, -, -, k4⟩ := GlobalTheory.T.padicHodgeProperties_conj_invariant l (Loc.PP l) F Ω O _ Bw n _ _ p (hc A)
    obtain ⟨a1, a2⟩ := (H.loc w σ hσ hP).2 A h O Bw hj
    exact ⟨k1 a1, fun τ LL' τ' hτ => k4 τ _ (a2 τ LL' τ' hτ)⟩
  · obtain ⟨-, k2, -, -⟩ := GlobalTheory.T.padicHodgeProperties_conj_invariant l (Loc.PP l) F Ω O _ Bw n _ _ p (hc A)
    exact k2 (H.crys w A h O Bw hj σ hσ hS)
end UpperTheory.Gal.SV
