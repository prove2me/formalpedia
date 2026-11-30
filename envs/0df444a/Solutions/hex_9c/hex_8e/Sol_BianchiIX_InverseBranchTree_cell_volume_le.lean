-- Prove2me | solution 1 for BianchiIX.InverseBranchTree.cell_volume_le
-- status  : ACCEPTED   (prove)
-- author  : @trppppp
-- created : 2026-11-04T17:56:34.665258+00:00
-- url     : https://prove2.me/submissions/d9b33911-13be-4122-955a-3838049f4817

import Definitions.hex_14.hex_9e.Def_BianchiIX_Statistics_GaussInverse
import Definitions.hex_be.hex_e5.Def_BianchiIX_Statistics_GaussCoding
import Definitions.hex_28.hex_9d.Def_BianchiIX_Statistics_GaussCylinders
import Definitions.hex_80.hex_f4.Def_BianchiIX_Statistics_BranchTree
import Definitions.hex_c1.hex_16.Def_BianchiIX_Statistics_TreeMeasure
import Theorems.hex_cc.hex_66.Thm_BianchiIX_InverseBranchTree_terminal_open
import Theorems.hex_80.hex_73.Thm_BianchiIX_InverseBranchTree_toRoot_injective
import Theorems.hex_64.hex_40.Thm_BianchiIX_digitPrefix_extendPositiveWord
import Theorems.hex_60.hex_48.Thm_BianchiIX_gaussPrefix_cylinder_measure_le
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.JacobianOneDim


open Set MeasureTheory
open scoped NNReal ENNReal
open BianchiIX
open BianchiIX.InverseBranchTree
variable (T : InverseBranchTree)


theorem solution (w : List ℕ+) {L : ℝ}
    (hK : T.terminal w ⊆ Ioo (0 : ℝ) 1)
    (hF : ∀ x ∈ T.terminal w, DifferentiableAt ℝ (T.toRoot w) x)
    (hbound : ∀ x ∈ T.terminal w, |deriv (T.toRoot w) x| ≤
      Real.exp L * |deriv (gaussWord (w.map (fun a : ℕ+ => (a : ℕ)))) x|) :
    volume (T.cell w) ≤ ENNReal.ofReal (Real.exp L) *
      volume (gaussCylinder (w.map (fun a : ℕ+ => (a : ℕ)))) := by
  have h := gaussPrefix_cylinder_measure_le (extendPositiveWord w) w.length (L := L)
    (T.terminal_open w).measurableSet hK hF (T.toRoot_injective w)
  simpa only [cell, digitPrefix_extendPositiveWord] using h
    (by simpa only [digitPrefix_extendPositiveWord] using hbound)
