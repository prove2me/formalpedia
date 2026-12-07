-- Prove2me | solution 2 for HsVirial.hardSphereParentDifferenceLinearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:43:36.752287+00:00
-- url     : https://prove2.me/submissions/4c9257c3-3055-42a0-ac5b-54f2360dae77

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (x : ι → ℝ) (i : ι) :
    hardSphereParentDifferenceLinearMap parent x i = match parent i with
      | none => x i
      | some p => x i - x p := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
