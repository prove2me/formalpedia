-- Prove2me | solution 1 for GlobalTheory.T.hecke_l_function_bottom_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:36:42.811398+00:00
-- url     : https://prove2.me/submissions/f442fad8-824f-4843-8a13-adcd8b7a4f15

import Mathlib
import Definitions.hex_96.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLFunctionBottomPair
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLFunctionBottomPairStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_49.hex_c3.Thm_GlobalTheory_AdTh_CcIs_norm
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_AdTh_SerOf_norm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_6f.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTwistColumns_TwistFactorAt_norm
import Theorems.hex_53.hex_3d.Thm_GlobalTheory_NormRatio_normBig_ratio
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → GlobalTheory.SqTop.LNe → GlobalTheory.SqTop.GBig fun {D} T _ _ G _ _ _ _ =>
  ∀ (δ t0 : ℂ) (i j : Fin D.R.m) (t t' : T) (Q Q' : ℕ) (P P' : GlobalTheory.NormSum.Pair D ⊤ δ t0 Q) (P₁ P₁' : GlobalTheory.NormSum.Pair D ⊤ δ t0 Q')
    (Λ Λ' : ℂ → ℂ), GlobalTheory.FunObj.SqNum.IsBottom G t i j (GlobalTheory.SqTop.modT G t) P P' →
    GlobalTheory.FunObj.SqNum.IsBottom G t' i j (GlobalTheory.SqTop.modT G t') P₁ P₁' →
    GlobalTheory.CMVal.IsHeckeL (GlobalTheory.FunObj.SqNum.nuH G t i j) Λ → GlobalTheory.CMVal.IsHeckeL (GlobalTheory.FunObj.SqNum.nuH G t' i j) Λ' →
    (P.norm : ℂ) * ∏ s ∈ Finset.Icc (1 - (GlobalTheory.SqTop.e0 D i j : ℤ)) (GlobalTheory.SqTop.h0 D i j : ℤ), Λ' s =
      (P₁.norm : ℂ) * ∏ s ∈ Finset.Icc (1 - (GlobalTheory.SqTop.e0 D i j : ℤ)) (GlobalTheory.SqTop.h0 D i j : ℤ), Λ s := by
  first | exact @GlobalTheory.NormRatio.normBig_ratio | exact GlobalTheory.NormRatio.normBig_ratio | (intros; apply GlobalTheory.NormRatio.normBig_ratio <;> assumption)
end _root_.GlobalTheory.T
