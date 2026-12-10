-- Prove2me | solution 1 for GlobalTheory.MBLow.Cl.exp_onto_torusExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:20:13.624294+00:00
-- url     : https://prove2.me/submissions/b968cd4b-f7f8-441e-962c-5757c03adcbb

import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_9c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductMulVecEqTransposeMulVec
import Theorems.hex_e4.hex_f7.Thm_GlobalTheory_MBLow_Cl_Exp_existsUnique_isPt
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_MBLow_Cl_Exp_exists_isPt
import Theorems.hex_e2.hex_bd.Thm_GlobalTheory_MBLow_Cl_Exp_IsPt_add
import Theorems.hex_d1.hex_72.Thm_GlobalTheory_MBLow_Cl_Exp_isPt_one_iff
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_MBLow_Cl_Exp_isPt_perV
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_ee.hex_ff.Thm_GlobalTheory_Ex_Arch_Dict_existsUnique_isPt
import Theorems.hex_a1.hex_d8.Thm_GlobalTheory_Ex_Arch_Dict_exists_isPt
import Theorems.hex_df.hex_b5.Thm_GlobalTheory_Ex_Arch_Dict_isPt_one_iff
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_LogDR_IsNabla_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl
namespace GlobalTheory.MBLow.Cl
theorem _root_.solution : AllCD fun {N} {g'} {r} {g} {bX} d σ => (∀ Z, ∃! h, d.IsPt σ Z h) ∧ (∀ h, ∃ Z, d.IsPt σ Z h) ∧ (∀ Z Z' h h', d.IsPt σ Z h → d.IsPt σ Z' h' → d.IsPt σ (Z + Z') (h * h')) ∧ (∀ Z, d.IsPt σ Z 1 ↔ ∃ M Nn, tP σ Nn = 0 ∧ Z = perV (d.full σ 0) M Nn) ∧ ∀ M Nn, d.IsPt σ (perV (d.full σ 0) M Nn) (N.io (∑ l, tP σ Nn l • bX l)) :=
  fun _ _ _ _ _ d σ => ⟨Exp.existsUnique_isPt d σ, Exp.exists_isPt d σ, fun _ _ _ _ h h' => Exp.IsPt.add d σ h h',
    Exp.isPt_one_iff d σ, Exp.isPt_perV d σ⟩
end GlobalTheory.MBLow.Cl
