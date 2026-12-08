-- Prove2me | solution 3 for HsVirial.hardSphereParentDifferenceLinearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:51:50.733156+00:00
-- url     : https://prove2.me/submissions/b440fb72-4fd8-4c5b-99fd-3b8bfd2403c1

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold parent; try unfold none; try unfold some; first | rfl | simp_all | ring | omega | grind | aesop)
