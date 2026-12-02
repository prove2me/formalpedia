-- Prove2me | solution 1 for Besicovitch.isOpen_colorBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:51:34.637446+00:00
-- url     : https://prove2.me/submissions/6ea3cf24-7877-41d1-b483-191215989cb0

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]
namespace Besicovitch
theorem _root_.solution (support : Finset SixPointIndex)
    (center : support → X)
    (radius : support → ℝ) (color : SixPointColor) :
    IsOpen (colorBallUnion support center radius color) :=
  isOpen_iUnion fun _ ↦ Metric.isOpen_ball
end Besicovitch
