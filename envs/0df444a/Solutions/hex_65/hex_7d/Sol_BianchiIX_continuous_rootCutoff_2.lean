-- Prove2me | solution 2 for BianchiIX.continuous_rootCutoff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:05:52.743119+00:00
-- url     : https://prove2.me/submissions/9ec23e9f-d38a-460d-b3f5-b0dcab75d9b1

import Definitions.hex_83.hex_51.Def_BianchiIX_Analysis_RootExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory
open scoped Topology
open BianchiIX
noncomputable section
theorem solution : Continuous rootCutoff := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rootCutoff; first | fun_prop | continuity | measurability | simp_all | aesop)
