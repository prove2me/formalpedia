-- Prove2me | solution 1 for GlobalTheory.DenSumPf.two_s_f_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:51:15.308429+00:00
-- url     : https://prove2.me/submissions/2aff9499-7f81-40e0-b126-bf6d1b41fe7e

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_f1.hex_c1.Thm_GlobalTheory_DenSumPf_halfRank_le_bigN
import Theorems.hex_a7.hex_0a.Thm_GlobalTheory_DenSumPf_bigN_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3f.hex_f2.Thm_Formalism_L2_G_Cmp_CmpHypR_hyp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop
variable {D : D7}
namespace GlobalTheory.DenSumPf
theorem _root_.solution (large₂ : SizeData₂ D) (hR : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows large₂) (i j : Fin D.R.m) {s : ℕ}
    (hs : s ≤ halfRank D i j) : ((2 * s * D.R.f : ℕ) : ℝ) ≤ large₂.sc.b := by
  obtain ⟨-, -, -, hm44, -, hmfN, -⟩ := hR
  have h1 : s ≤ 8 * (D.R.N D.R.m) ^ 2 := hs.trans ((halfRank_le_bigN i j).trans (bigN_le D))
  have hd : 1 ≤ D.host.d := D.host.hyp.2.1.one_lt.le
  have h2 : 2 * s * D.R.f ≤ D.R.m * D.R.f * (D.R.N D.R.m) ^ 2 * D.host.d := by
    generalize (D.R.N D.R.m) ^ 2 = M at h1 ⊢
    calc 2 * s * D.R.f ≤ 16 * M * D.R.f := Nat.mul_le_mul_right _ (by omega)
      _ = 16 * (D.R.f * M) := by ring
      _ ≤ D.R.m * (D.R.f * M) := Nat.mul_le_mul_right _ (by omega)
      _ = D.R.m * D.R.f * M * 1 := by ring
      _ ≤ D.R.m * D.R.f * M * D.host.d := Nat.mul_le_mul_left _ hd
  calc ((2 * s * D.R.f : ℕ) : ℝ) ≤ ((D.R.m * D.R.f * (D.R.N D.R.m) ^ 2 * D.host.d : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ large₂.sc.b := by push_cast; exact hmfN
end GlobalTheory.DenSumPf
