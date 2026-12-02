-- Prove2me | solution 1 for Besicovitch.measurableSet_finiteBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:44.826963+00:00
-- url     : https://prove2.me/submissions/0b17c796-dce2-4a11-bdac-2c215bdf0be1

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Theorems.hex_de.hex_af.Thm_Besicovitch_isOpen_finiteBallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset ι} [MeasurableSpace X]
    [OpensMeasurableSpace X] (center : support → X) (radius : support → ℝ) :
    MeasurableSet (finiteBallUnion support center radius) :=
  (isOpen_finiteBallUnion center radius).measurableSet
end Besicovitch
