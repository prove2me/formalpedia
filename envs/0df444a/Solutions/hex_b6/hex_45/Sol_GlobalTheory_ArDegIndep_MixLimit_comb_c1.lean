-- Prove2me | solution 1 for GlobalTheory.ArDegIndep.MixLimit.comb_c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:10:57.98087+00:00
-- url     : https://prove2.me/submissions/252c15ed-9b6a-4361-9f28-392d9b68bca2

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncationStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionLogGrowthStatement
import Definitions.hex_cf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialPshLimitStatement
import Definitions.hex_41.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionConvergesLocallyStatement
import Definitions.hex_80.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralDifferenceZero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_25.hex_19.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_add
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_e6.hex_a5.Thm_GlobalTheory_LineNorm_Good_add
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_LogDR_IsNabla_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_Mean4O_InterpFam_TwiceDifferentiableInChart_add
import Theorems.hex_b6.hex_0b.Thm_GlobalTheory_Mean4O_InterpFam_lv_add
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_Mean4O_InterpFam_lv_rsmul
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_Mean4O_InterpFam_twice_differentiable_of_potential
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_90.hex_85.Thm_GlobalTheory_ShFam_Hor_PolyBd_PB_add
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.MixLimit
open GlobalTheory.Mean4O.InterpFam
namespace GlobalTheory.ArDegIndep.MixLimit
theorem _root_.solution {D : D7} {Y : ShimX D.what₂.Tau} (T : Real0 Y) (B : ℝ) (c : Y.Comp) (u : Wt Y) (g : (T.M c).Fun)
    (hg : (T.M c).Smooth g) (σ : Fin ((T.M c).n + 1)) {K : ℝ}
    (h : Comb ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ) K
      ((T.F c).th u σ + (LocPot.ofFun fun _ => (0 : ℝ)).rsmul 0 + LocPot.ofFun (g σ))) :
    Comb ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ) K ((T.K B c).c1 (T.L B c u + (T.K B c).ar g) σ) := by
  have lev : LeviEq ((T.M c).A σ) ((T.K B c).c1 (T.L B c u + (T.K B c).ar g) σ)
      ((T.F c).th u σ + (LocPot.ofFun fun _ => (0 : ℝ)).rsmul 0 + LocPot.ofFun (g σ)) := by
    intro j y hy w
    have pot := fun v => twice_differentiable_of_potential ((T.K B c).firstChern_isPotential v σ) hy
    have ht := twice_differentiable_of_potential (T.th_pot c u σ) hy
    have h0 := twice_differentiable_of_potential (isPotential_ofFun ((T.M c).A σ) (fun _ => (0 : ℝ)) fun _ => contDiffOn_const) hy
    have hgc := twice_differentiable_of_potential (isPotential_ofFun ((T.M c).A σ) _ (hg σ)) hy
    rw [(T.K B c).isOneCochain_add _ _ σ j y hy w, lv_add (pot _) (pot _), T.c1_L B c u σ j y hy w,
      (T.K B c).c1_ar g hg σ j y hy w, lv_add (ht.add (h0.rsmul 0)) hgc, lv_add ht (h0.rsmul 0), lv_rsmul h0,
      zero_mul, add_zero]
  obtain ⟨-, T', cc, h1, h2⟩ := h
  exact ⟨(T.K B c).firstChern_isPotential _ σ, T', cc, h1, fun j y hy hz w => (lev j y hy w).trans (h2 j y hy hz w)⟩
end GlobalTheory.ArDegIndep.MixLimit
