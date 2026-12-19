-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.AtDatumEvaluation.holdsW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T04:35:35.651376+00:00
-- url     : https://prove2.me/submissions/cbb30a72-89b3-4327-90e8-028768e9156f

import Mathlib
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfDat
import Definitions.hex_d0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBare
import Definitions.hex_2a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CopyLIntegral
import Definitions.hex_ef.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsUIff
import Definitions.hex_71.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoverFieldOfWeberLev
import Definitions.hex_9f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LUnifAtDat
import Definitions.hex_07.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtDatLIntegral
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_90.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LargeCoefficientFieldContainsTwistValuesStatement
import Definitions.hex_e3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspParamOfGreenParametrisationStatement
import Definitions.hex_75.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantLabelMapTwistCuspidalLabel
import Definitions.hex_5f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GreenSeriesIdempotentEqClassFunctionIdempotentStatement
import Definitions.hex_26.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormMapRowThreeLevelOfCharacterisation
import Definitions.hex_fd.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIoExtensionOfWeakCharacterisationFramesStatement
import Definitions.hex_a8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDataSizedFamilyStatement
import Definitions.hex_32.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsFromPrintedInputs
import Theorems.hex_1e.hex_7f.Thm_GlobalTheory_Mem_R3_Rw_AtDatumEvaluation_atDat_holds
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_DIV_Ev_and
import Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1a.hex_98.Thm_GlobalTheory_BigTop_EvPt_and
import Theorems.hex_5d.hex_b1.Thm_GlobalTheory_CoreTrace_Rel_trans
import Theorems.hex_91.hex_8a.Thm_GlobalTheory_Core_Rk_Pts_EvAll_and
import Theorems.hex_90.hex_1b.Thm_GlobalTheory_Core_Rk_Row_and
import Theorems.hex_87.hex_fe.Thm_GlobalTheory_CovTop_EvTied_and
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_77.hex_6f.Thm_GlobalTheory_Mem_Top_Bl_AtDat_and
import Theorems.hex_02.hex_30.Thm_GlobalTheory_Mem_Top_Bl_StepW_and
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_3f.hex_53.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_and
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_8a.hex_f8.Thm_GlobalTheory_SphLabelOps_SameDC_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn
open GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2
open GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.AtDatumEvaluation
open GlobalTheory.Mem.Top.GroupRetwisting
namespace GlobalTheory.Mem.R3.Rw.AtDatumEvaluation
theorem _root_.solution : Hypotheses3 → GlobalTheory.Published.RegularisedSiegelWeilFirstTerm → GlobalTheory.Published.HeckeLPartialContinuation → (StepW Start fun K B f T w => ∀ (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl) (z : GlobalTheory.Mem.R3.Dat (w.st Z) w.I hX T Wt), GrpTrue Z.N f → GlobalTheory.Mem.R3.GrpAt (w.st Z) w.I → DV.KapDef (w.D Z) → z.R.toRealDat.ExAt → GlobalTheory.RealGeo.InGeo z.geo → CoreP z → GIs2 K w Z.G → Wt = z.W1 (F0K K.s (w.D Z)) → (∀ v ∈ Wt, B.places.resChar v ∈ T.pl) → GlobalTheory.CuspMult.MultEq z.R.toRealDat ∧ Formalism.IndefR.Rat.RowTest (z.R.toCx3 z.F)) → WeightCaseCondition := fun hP hS hL H =>
  (StepW.and H ((StepW.of_all fun _ _ _ _ _ _ _ s => s.1 : StepW Start Pinned).trans (atDat_holds hP hS hL))).trans
    (StepW.of_all fun _ _ _ _ _ _ _ G Z hX Wt z a b k c d e g u v =>
      G.2 Z hX Wt z a b c d (G.1 Z hX Wt z a b k c d e g u v).1 (G.1 Z hX Wt z a b k c d e g u v).2)
end GlobalTheory.Mem.R3.Rw.AtDatumEvaluation
