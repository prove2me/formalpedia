-- Prove2me | solution 1 for Formalism.MainNotions.DIV.theta_valuation_bound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:02:10.842725+00:00
-- url     : https://prove2.me/submissions/172e378f-0715-4a23-89f0-d17037c79958

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_fc.hex_f8.Thm_Formalism_MainNotions_DIV_JetSit_depth_le
import Theorems.hex_67.hex_b4.Thm_Formalism_MainNotions_DIV_phiCy_nonneg
import Theorems.hex_df.hex_46.Thm_Formalism_MainNotions_DIV_Cd_le_RRPP
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {D : D7} (L : SizeData₂ D) {V : DivX D} {Lc : placeRankTwoOne.Loc D V} (X : sizeConstantAtParamsWeight.Loc D V Lc)
namespace Formalism.MainNotions.DIV
theorem _root_.solution {P : ModuliIntegralCharts.Prov D} (T : TieJet X P) (CP AP Crr : ℝ) (hR : 2 ≤ Crr) (hC : 16 ≤ CP)
    (hA : 7 ≤ AP) (h : ModuliIntegralCharts.LinkConditions D P) (s : X.ThF) (hl : (X.thF s).l.Prime)
    (hc : Nat.Coprime (X.thF s).l (X.thF s).q) :
    (X.thF s).minVTheta ≤ (X.thF s).nuLoc +
      sizeConstantAtParamsWeight.RR D Crr * sizeConstantAtParamsWeight.PP D L CP AP * ((X.thF s).DF : ℝ) ^ 2 / ((X.thF s).q : ℝ) * (X.thF s).phic := by
  have h1 := (T.sit s hl hc).depth_le hl h _ _ (T.theta_def s hl hc) (T.nuLoc_def s hl hc)
  have hφ := phiCy_nonneg (P.loc (T.sit s hl hc).w (X.thF s).l) (T.sit s hl hc).y
  have hK := Cd_le_RRPP D L CP AP Crr hR hC hA _ (T.rk_le s hl hc)
  rw [T.phic_eq s hl hc]
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hφ))
  unfold ModuliIntegralCharts.Loc.cJ
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (Nat.cast_nonneg _)
end Formalism.MainNotions.DIV
