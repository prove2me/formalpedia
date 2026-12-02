-- Prove2me | solution 1 for Besicovitch.IsStraightMeasure.exists_children
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:28.419553+00:00
-- url     : https://prove2.me/submissions/035ea268-b3c3-41ba-a878-2d0cccb0849a

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_85.hex_16.Def_Besicovitch_BPC_Extraction
public import Theorems.hex_13.hex_bb.Thm_Besicovitch_IsStraightMeasure_exists_dist_gt


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
namespace Besicovitch
namespace IsStraightMeasure
theorem _root_.solution {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (hμ : IsStraightMeasure μ) {e : Set X}
    (he : MeasurableSet e) {root : X} {d γ : ℝ}
    (hmass : ENNReal.ofReal (2 * γ * d) < μ (e ∩ Metric.ball root d)) :
    ∃ left ∈ e ∩ Metric.ball root d, ∃ right ∈ e ∩ Metric.ball root d,
      2 * γ * d < dist left right := by
  exact hμ.exists_dist_gt (he.inter Metric.isOpen_ball.measurableSet) hmass
end IsStraightMeasure
end Besicovitch
