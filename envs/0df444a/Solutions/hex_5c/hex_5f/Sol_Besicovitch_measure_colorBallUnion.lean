-- Prove2me | solution 1 for Besicovitch.measure_colorBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:05.979775+00:00
-- url     : https://prove2.me/submissions/6ee2e7d4-2884-47d9-a533-da219d92ff36

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
public import Theorems.hex_f6.hex_53.Thm_Besicovitch_mem_colorBallUnion
public import Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
public import Theorems.hex_e4.hex_d0.Thm_Besicovitch_setEDist_empty_left
attribute [local simp] Besicovitch.finiteBallUnion_nonempty
attribute [local simp] Besicovitch.mem_finiteBallUnion
attribute [local simp] Besicovitch.setEDist_empty_left


attribute [local simp] Besicovitch.mem_colorBallUnion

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
theorem _root_.solution {support : Finset SixPointIndex}
    (center : support → X)
    (radius : support → ℝ) (color : SixPointColor) (μ : Measure X)
    (hdisjoint : ∀ i j : support, i ≠ j → i.1.1 = j.1.1 →
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j))) :
    μ (colorBallUnion support center radius color) =
      ∑ i : {i : support // i.1.1 = color}, μ (Metric.ball (center i.1) (radius i.1)) := by
  rw [colorBallUnion, measure_iUnion]
  · exact tsum_fintype _
  · intro i j hij
    apply hdisjoint i.1 j.1
    · exact fun h ↦ hij (Subtype.ext h)
    · exact i.2.trans j.2.symm
  · exact fun _ ↦ measurableSet_ball
end Besicovitch
