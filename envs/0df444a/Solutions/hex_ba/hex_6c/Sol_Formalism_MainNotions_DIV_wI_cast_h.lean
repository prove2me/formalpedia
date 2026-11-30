-- Prove2me | solution 1 for Formalism.MainNotions.DIV.wI_cast_h
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:47.611528+00:00
-- url     : https://prove2.me/submissions/cdecedd4-e9d5-447f-a536-5da67da1d973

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
import Theorems.hex_b2.hex_8a.Thm_Formalism_BasicNotions_DV_eQ_cast
import Theorems.hex_f7.hex_f0.Thm_Formalism_BasicNotions_DV_eQ_int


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
theorem _root_.solution (D : D7) (j : ℕ) (τ : D.what₂.Tau) : ((placeRankTwoOne.wI D j τ : ℤ) : ℝ) = DV.wSz D j τ := by
  obtain ⟨z, hz⟩ := DV.eQ_int D j τ
  have h : DV.wSz D j τ = (z : ℝ) := by rw [← DV.eQ_cast, hz, Rat.cast_intCast]
  unfold placeRankTwoOne.wI
  rw [h, round_intCast]
end Formalism.MainNotions.DIV
