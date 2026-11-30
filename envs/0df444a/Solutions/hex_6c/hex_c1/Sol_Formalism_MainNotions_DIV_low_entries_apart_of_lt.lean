-- Prove2me | solution 1 for Formalism.MainNotions.DIV.low_entries_apart_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:51:41.41529+00:00
-- url     : https://prove2.me/submissions/d049b1bb-63cc-42a1-b34b-005a4c627d2d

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
import Theorems.hex_ed.hex_bc.Thm_Formalism_MainNotions_DIV_steps_sum
import Theorems.hex_9e.hex_f1.Thm_Formalism_MainNotions_DIV_kapW_sub_same
import Theorems.hex_f2.hex_f8.Thm_Formalism_MainNotions_DIV_sgR_step_low
import Theorems.hex_6e.hex_7f.Thm_Formalism_MainNotions_DIV_six_le_h0
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
variable (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include P hK h1 h2
namespace Formalism.MainNotions.DIV
theorem _root_.solution (τ : D.what₂.Tau) (i i' : Fin D.R.r) (hi : D.R.k - 1 ≤ i.1) (hlt : i.1 < i'.1)
    (hb : i.1 < (D.R.sigW j).1 ↔ i'.1 < (D.R.sigW j).1) :
    LevelStarExponents.h0 L - 1 ≤ (DV.kapW D j τ i : ℝ) - DV.kapW D j τ i' := by
  have h6 := six_le_h0 D L P
  have s1 := steps_sum (sgR D τ) (D.R.k - 1) D.R.r (LevelStarExponents.h0 L) (fun a ha ha' => sgR_step_low D L P τ a ha ha') i.1 hi i'.1
    hlt.le i'.2
  rw [kapW_sub_same D hK j h1 h2 τ i i' hb]
  have c : (1 : ℝ) ≤ (i'.1 : ℝ) - i.1 := by
    have : (i.1 : ℝ) + 1 ≤ (i'.1 : ℝ) := by exact_mod_cast hlt
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 c) (by linarith : (0 : ℝ) ≤ LevelStarExponents.h0 L - 1)]
end Formalism.MainNotions.DIV
