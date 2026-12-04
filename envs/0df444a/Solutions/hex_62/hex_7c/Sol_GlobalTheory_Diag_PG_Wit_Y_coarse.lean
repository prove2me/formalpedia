-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.Y_coarse
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:13:10.600163+00:00
-- url     : https://prove2.me/submissions/1d18cc14-f78a-4d44-9d3e-18913558e2a6

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
theorem solution : P 1 ^ ((11 : ℝ) / 2) ≤ 64 := by
  rw [show P 1 = 2 by unfold P; norm_num]
  calc (2 : ℝ) ^ ((11 : ℝ) / 2) ≤ (2 : ℝ) ^ ((6 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 64 := by rw [Real.rpow_natCast]; norm_num
