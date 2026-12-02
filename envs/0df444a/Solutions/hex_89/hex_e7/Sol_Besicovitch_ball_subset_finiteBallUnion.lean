-- Prove2me | solution 1 for Besicovitch.ball_subset_finiteBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:34.970713+00:00
-- url     : https://prove2.me/submissions/aff7c4c6-411c-4851-900b-b44d4ffa74f7

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset ι} (center : support → X)
    (radius : support → ℝ) (i : support) :
    Metric.ball (center i) (radius i) ⊆ finiteBallUnion support center radius :=
  subset_iUnion (fun j : support ↦ Metric.ball (center j) (radius j)) i
end Besicovitch
