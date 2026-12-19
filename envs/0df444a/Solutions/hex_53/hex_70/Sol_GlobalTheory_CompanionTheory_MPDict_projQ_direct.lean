-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.projQ_direct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T03:15:03.171506+00:00
-- url     : https://prove2.me/submissions/76d8c949-d56f-4192-b885-6d3631bc462e

import Definitions.hex_ed.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_HeightsOfFormMix
import Definitions.hex_75.hex_05.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithIntersectionSystemOfPoincareLelongStatement
import Definitions.hex_5f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusOfFormMixedProjectionStatement
import Definitions.hex_7f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RationalityOfResolutionStatementStatement
import Definitions.hex_0c.hex_37.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_CycleHeightFormulas_CombLineSingle
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_48.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DimClosureGenericPt
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DimOfIsArithVar
import Definitions.hex_6e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegralEq
import Definitions.hex_a1.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VertEq
import Definitions.hex_6c.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadExistsStatement
import Definitions.hex_b1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadCombinationStatement
import Definitions.hex_8b.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionaryStatement
import Definitions.hex_45.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleCodimensionOneStatement
import Definitions.hex_4f.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExistsStatement
import Definitions.hex_7b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRationalStatement
import Definitions.hex_27.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegrableOnStatement
import Definitions.hex_95.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsFurther
import Definitions.hex_a5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPointLengthFormulaStatement
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCurveIntersectionFormulaStatement
import Definitions.hex_c4.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightEqOfFullIntersectionSystemStatement
import Definitions.hex_17.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentityStatement
import Definitions.hex_99.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianLineBundleSmoothStatement
import Definitions.hex_a0.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_CycleHeightFormulas_CycleHeightsDirect
import Theorems.hex_63.hex_70.Thm_GlobalTheory_CompanionTheory_MPDict_height_eq_direct
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_CompanionTheory_MPDict_DimVar_isArithVar_ptIdeal
import Theorems.hex_7e.hex_10.Thm_GlobalTheory_CompanionTheory_MPDict_FnDeg_relfinrank_blockFnField_sv
import Theorems.hex_9d.hex_a4.Thm_GlobalTheory_CompanionTheory_MPDict_HermRep_exists_isHermRep
import Theorems.hex_67.hex_0e.Thm_GlobalTheory_CompanionTheory_MPDict_ProjImage_imageZ_ptIdeal
import Theorems.hex_66.hex_01.Thm_GlobalTheory_CompanionTheory_MPDict_charZero_genericPt
import Theorems.hex_90.hex_95.Thm_GlobalTheory_CompanionTheory_MPDict_charZero_image
import Theorems.hex_fc.hex_3c.Thm_GlobalTheory_CompanionTheory_MPDict_dim_closure_genericPt
import Theorems.hex_83.hex_f0.Thm_GlobalTheory_CompanionTheory_MPDict_isBlockMap_sv
import Theorems.hex_83.hex_5b.Thm_GlobalTheory_CompanionTheory_MPDict_isHermRep_pull
import Theorems.hex_00.hex_8f.Thm_GlobalTheory_CompanionTheory_MPDict_isPullHerm_pullLine
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_CompanionTheory_MPSmooth_smooth_of_isHermRep
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_19.hex_ef.Thm_GlobalTheory_LocM_FJ_GrTriv_IsVal_change
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_09.hex_6b.Thm_GlobalTheory_PolFan_MultCellsAmong_succ
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_f6.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_constLine_57fa38cec3e1
import Theorems.hex_4c.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_powLine_0fa680ec5448
import Theorems.hex_e0.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_powLine_a_f9bfe1b1482d
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_83.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_pf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine IsSmoothHerm IsHorizontal divSupp multAt geoNum charOf ptsIntegral
  IsIntersectionFamily IntersectionSystem IsFullIntersectionSystem)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat RatRStatement)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet (powLine powLine_a constLine isSmoothHerm_powLine isSmoothHerm_constLine)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict
open GlobalTheory.ArithmeticHeightTower ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
namespace GlobalTheory.CompanionTheory.MPDict
theorem _root_.solution (hAIS : Geo.ArithIntersectionSystemStatement)
    (hK : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement) : ProjQ := by
  obtain ⟨II, hII⟩ := hAIS
  intro n' m n Y _ j' _ e hvar hdim hdeg M hM h h' hh hh'
  let j : Y ⟶ MP ℤ (m + 1) (consN n' n) := j'
  haveI : IsClosedImmersion j := ‹IsClosedImmersion j'›
  obtain ⟨A, hA⟩ := GlobalTheory.CompanionTheory.MPDict.HermRep.exists_isHermRep m n M hM
  have hA' := GlobalTheory.CompanionTheory.MPDict.isHermRep_pull n' m n M A hA
  have hS := GlobalTheory.CompanionTheory.MPSmooth.smooth_of_isHermRep m n M A hA
  haveI hc : CharZero ((MP ℤ (m + 1) (consN n' n)).residueField (j (genericPoint Y))) := charZero_genericPt hvar
  haveI hc' : CharZero ((MP ℤ m n).residueField (qpSnd n' m n (j (genericPoint Y)))) := charZero_image _ _ _ _
  have hP' : Geo.IsArithVar (ptIdeal (j (genericPoint Y))) (e + 1) :=
    GlobalTheory.CompanionTheory.MPDict.DimVar.isArithVar_ptIdeal (m + 1) (consN n' n) _ _ hc (dim_closure_genericPt hvar)
  have hP : Geo.IsArithVar (ptIdeal (qpSnd n' m n (j (genericPoint Y)))) (e + 1) := GlobalTheory.CompanionTheory.MPDict.DimVar.isArithVar_ptIdeal m n _ _ hc' hdim
  have e₁ := height_eq_direct hK II hII (m + 1) (consN n' n) _ _ hA' h' hh' _ _ hP'
  have e₂ := height_eq_direct hK II hII m n M A hA h hh _ _ hP
  have hi := GlobalTheory.CompanionTheory.MPDict.ProjImage.imageZ_ptIdeal n' m n (j (genericPoint Y))
  have pf := hII.2.2.1 (Fin (m + 1)) (Bk n) (Fin (m + 2)) (Bk (consN n' n)) Fin.succ (sv n' n)
    ((MP ℤ (m + 1) (consN n' n)).residueField (j (genericPoint Y))) (ptCoord (j (genericPoint Y))) (e + 1)
    (fun _ => A) (fun _ => pullLine n' A) (isBlockMap_sv n' n) hP' (by
      change Geo.IsArithVar (imageZ (sv n' n) (ptIdeal (j (genericPoint Y)))) (e + 1)
      rw [hi]; exact hP) (fun _ => hS)
    (fun _ => isPullHerm_pullLine n' A)
  have hd := GlobalTheory.CompanionTheory.MPDict.FnDeg.relfinrank_blockFnField_sv n' m n (j (genericPoint Y))
  have hd' : (IntermediateField.relfinrank (blockFnField (ptCoord (j (genericPoint Y)) ∘ sv n' n)) (blockFnField (ptCoord (j (genericPoint Y)))) : ℝ) = ((qpSnd n' m n).residueDegree (j (genericPoint Y)) : ℝ) := by
    exact_mod_cast hd
  rw [hd'] at pf
  change II _ _ (ptIdeal (j (genericPoint Y))) _ _ = _ * II _ _ (imageZ (sv n' n) (ptIdeal (j (genericPoint Y)))) _ _ at pf
  rw [hi] at pf
  refine e₁.trans (pf.trans ?_)
  exact congrArg (fun t => (((qpSnd n' m n).residueDegree (j (genericPoint Y)) : ℕ) : ℝ) * t) e₂.symm
end GlobalTheory.CompanionTheory.MPDict
