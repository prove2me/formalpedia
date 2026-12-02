-- Prove2me | solution 1 for Besicovitch.SixPointPacking.disjoint_ballAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:54:13.492157+00:00
-- url     : https://prove2.me/submissions/28e47e8e-a4c3-4056-8a5a-72efc56f8105

module
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {normalized physical : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking normalized)
    (physical : SixPointConfiguration E) {scale : ℝ} (hscale : 0 ≤ scale)
    (hdistance : ∀ i j : packing.support,
      dist (physical i.1.1 i.1.2) (physical j.1.1 j.1.2) =
        scale * dist (normalized i.1.1 i.1.2) (normalized j.1.1 j.1.2))
    (i j : packing.support) (hij : i ≠ j) (hcolor : i.1.1 = j.1.1) :
    Disjoint (Metric.ball (physical i.1.1 i.1.2) (scale * packing.radius i))
      (Metric.ball (physical j.1.1 j.1.2) (scale * packing.radius j)) := by
  apply Metric.ball_disjoint_ball
  rw [hdistance i j]
  calc
    scale * (packing.radius i : ℝ) + scale * packing.radius j =
        scale * ((packing.radius i : ℝ) + packing.radius j) := by ring
    _ ≤ scale * dist (normalized i.1.1 i.1.2) (normalized j.1.1 j.1.2) :=
      mul_le_mul_of_nonneg_left (packing.same_color_disjoint i j hij hcolor) hscale
end Besicovitch.SixPointPacking
