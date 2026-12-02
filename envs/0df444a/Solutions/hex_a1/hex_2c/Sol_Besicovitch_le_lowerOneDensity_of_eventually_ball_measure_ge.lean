-- Prove2me | solution 1 for Besicovitch.le_lowerOneDensity_of_eventually_ball_measure_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:09.41849+00:00
-- url     : https://prove2.me/submissions/18665cb6-10e5-4186-a282-8187d9caa990

module
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution
    {s : Set X} {x : X}
    {beta scale : ℝ} (hbeta : 0 ≤ beta) (hscale : 0 < scale)
    (hmass : ∀ r : ℝ, 0 < r → r < scale →
      ENNReal.ofReal (2 * beta * r) ≤ μH[1] (s ∩ Metric.ball x r)) :
    ENNReal.ofReal beta ≤ lowerOneDensity s x := by
  rw [lowerOneDensity]
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [Ioc_mem_nhdsGT (half_pos hscale)] with r hr
  have hr_scale : r < scale := hr.2.trans_lt (half_lt_self hscale)
  have hden_pos : ENNReal.ofReal (2 * r) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (by norm_num) hr.1)).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hden_pos) (Or.inl ENNReal.ofReal_ne_top)]
  calc
    ENNReal.ofReal beta * ENNReal.ofReal (2 * r) =
        ENNReal.ofReal (2 * beta * r) := by
      rw [← ENNReal.ofReal_mul hbeta]
      congr 1
      ring
    _ ≤ μH[1] (s ∩ Metric.ball x r) := hmass r hr.1 hr_scale
end Besicovitch
