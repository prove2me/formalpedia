-- Prove2me | solution 1 for Besicovitch.diam_diameterThickening_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:18.74972+00:00
-- url     : https://prove2.me/submissions/8ab9925d-8dc4-4e09-838c-20eccdd3c148

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {p : ℝ} (hp : 0 ≤ p) (s : Set X) :
    Metric.diam (diameterThickening p s) ≤ (2 * p + 1) * Metric.diam s := by
  rw [diameterThickening]
  calc
    Metric.diam (Metric.thickening (p * Metric.diam s) s) ≤
        Metric.diam s + 2 * (p * Metric.diam s) :=
      Metric.diam_thickening_le s (mul_nonneg hp Metric.diam_nonneg)
    _ = (2 * p + 1) * Metric.diam s := by ring
end Besicovitch
