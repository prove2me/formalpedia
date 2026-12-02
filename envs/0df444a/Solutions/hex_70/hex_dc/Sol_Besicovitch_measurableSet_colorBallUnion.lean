-- Prove2me | solution 1 for Besicovitch.measurableSet_colorBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:02.341457+00:00
-- url     : https://prove2.me/submissions/ea99c532-9ad1-42b3-b31e-6d820d6a6584

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
public import Theorems.hex_73.hex_8e.Thm_Besicovitch_isOpen_colorBallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]
variable [MeasurableSpace X] [OpensMeasurableSpace X]
namespace Besicovitch
theorem _root_.solution (support : Finset SixPointIndex)
    (center : support → X) (radius : support → ℝ)
    (color : SixPointColor) :
    MeasurableSet (colorBallUnion support center radius color) :=
  (isOpen_colorBallUnion support center radius color).measurableSet
end Besicovitch
