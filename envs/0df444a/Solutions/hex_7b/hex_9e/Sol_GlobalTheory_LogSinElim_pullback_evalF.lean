-- Prove2me | solution 1 for GlobalTheory.LogSinElim.pullback_evalF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:37:09.127425+00:00
-- url     : https://prove2.me/submissions/a7804e42-9e76-4bdb-8ae2-d0c71b72d028

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFourthStatement
import Definitions.hex_83.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFifthStatement
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_41.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFirst
import Theorems.hex_31.hex_b3.Thm_P2M_GlobalTheory_LogSinElim_evalF_add__4ca493c8b7be
import Theorems.hex_e3.hex_35.Thm_P2M_GlobalTheory_LogSinElim_evalF_mul__472ba2fbb898
import Theorems.hex_81.hex_7c.Thm_P2M_GlobalTheory_LogSinElim_evalF_X__b17028fb4166
import Theorems.hex_eb.hex_ea.Thm_P2M_GlobalTheory_LogSinElim_evalF_C__0811be2c90c4
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_bd.hex_d1.Thm_GlobalTheory_ChernReal_IsConj_add
import Theorems.hex_c0.hex_f2.Thm_GlobalTheory_CurveDens_IsDens_add
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_25.hex_19.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_add
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_LogDR_IsNabla_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_b7.hex_9a.Thm_GlobalTheory_MixDens_IsDens_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_add
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_T_smoothForms_calculus_holomorphicAtlas
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.LogSinElim
variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n n' : ℕ} (A : HolAtlas M n) (A' : HolAtlas M' n')
  {ι κ : Type} (w : ι → A.Pt → Ev n) (w' : κ → A'.Pt → Ev n')
namespace GlobalTheory.LogSinElim
theorem _root_.solution (f : M' → M) (hf : A.IsHolo A' f) (s : ι → MvPolynomial κ ℝ)
    (hs : ∀ i, A.pullback A' f (fld A (w i)) = evalF A' w' (s i)) (P : MvPolynomial ι ℝ) :
    A.pullback A' f (evalF A w P) = evalF A' w' (aeval s P) := by
  have hp := ((GlobalTheory.T.smoothForms_calculus_holomorphicAtlas M n A).2.2.2.2 M' n' A' f hf)
  induction P using MvPolynomial.induction_on with
  | C r => rw [evalF_C', aeval_C, algebraMap_eq, evalF_C', (hp.2 (r : ℂ) 1 1).2.2.1, hp.1]
  | add P Q hP hQ => rw [evalF_add', (hp.2 1 _ _).1, hP, hQ, map_add, evalF_add']
  | mul_X P i hP => rw [evalF_mul', (hp.2 1 _ _).2.1, hP, evalF_X', hs, map_mul, aeval_X, evalF_mul']
end GlobalTheory.LogSinElim
