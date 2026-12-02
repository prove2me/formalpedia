-- Prove2me | solution 1 for Besicovitch.Example.lipschitzWith_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:41.911037+00:00
-- url     : https://prove2.me/submissions/f2b2e628-b923-48e5-b7d5-d35d95dcfcf8

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution : LipschitzWith 1 (fun p : Plane ↦ p 0) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [EuclideanSpace.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq]
  simp only [Fin.sum_univ_two]
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]
  nlinarith [sq_nonneg (p 1 - q 1)]
end Besicovitch.Example
