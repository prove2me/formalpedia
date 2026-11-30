-- Prove2me | solution 1 for Formalism.MainNotions.DIV.kapW_sub_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:01:12.686146+00:00
-- url     : https://prove2.me/submissions/923efd4a-a096-426d-b236-7965c149480e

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
import Theorems.hex_78.hex_ed.Thm_Formalism_MainNotions_DIV_kapW_big
import Theorems.hex_dd.hex_ce.Thm_Formalism_MainNotions_DIV_kapW_small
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
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau) (i i' : Fin D.R.r)
    (h : i.1 < (D.R.sigW j).1 ↔ i'.1 < (D.R.sigW j).1) :
    (DV.kapW D j τ i : ℝ) - DV.kapW D j τ i' = sgR D τ i.1 - sgR D τ i'.1 + ((i.1 : ℝ) - i'.1) := by
  by_cases hi : i.1 < (D.R.sigW j).1
  · rw [kapW_big D hK j h1 h2 τ i hi, kapW_big D hK j h1 h2 τ i' (h.1 hi)]
    ring
  · have hi' : ¬ i'.1 < (D.R.sigW j).1 := fun h' => hi (h.2 h')
    rw [kapW_small D hK j h1 h2 τ i (by omega), kapW_small D hK j h1 h2 τ i' (by omega)]
    ring
end Formalism.MainNotions.DIV
