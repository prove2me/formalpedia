-- Prove2me | solution 1 for DeGiorgi.lintegral_rpow_abs_unitBallExtension_sub_le_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:15.469626+00:00
-- url     : https://prove2.me/submissions/7b149734-1b35-476d-beec-9079b5fd5736

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_fc.hex_87.Thm_DeGiorgi_unitBallExtension_eq_zero_of_two_le_norm
import Theorems.hex_57.hex_09.Thm_DeGiorgi_ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere
import Theorems.hex_3c.hex_33.Thm_DeGiorgi_disjoint_ball_zero_one_outerShell
import Theorems.hex_84.hex_49.Thm_DeGiorgi_disjoint_ball_zero_one_outerShell_union_sphere
import Theorems.hex_3b.hex_f6.Thm_DeGiorgi_lintegral_outerShell_comp_inversion_le
import Theorems.hex_08.hex_b0.Thm_DeGiorgi_measurableSet_unitBallOuterShell
import Theorems.hex_21.hex_91.Thm_DeGiorgi_unitBallExtension_eq_of_mem_ball
import Theorems.hex_9c.hex_a9.Thm_DeGiorgi_unitBallExtension_sub
import Theorems.hex_96.hex_c8.Thm_DeGiorgi_unitBallInnerShell_subset_ball_zero_one
import Theorems.hex_63.hex_dd.Thm_DeGiorgi_unitBallRetraction_eq_inversion_of_mem_outerShell

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma lintegral_rpow_abs_unitBallExtension_outerShell_le
    {p : ℝ} (hp : 0 ≤ p) {u : E → ℝ} :
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume := by
  let Φ : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  calc
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ ∫⁻ x in unitBallOuterShell (d := d), Φ (inv x) ∂volume := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_unitBallOuterShell]
          refine Filter.Eventually.of_forall ?_
          intro x hx
          have hcut_nonneg : 0 ≤ unitBallCutoff (d := d) x := by
            unfold unitBallCutoff
            exact le_min (by positivity) (le_max_right _ _)
          have hcut_le : unitBallCutoff (d := d) x ≤ 1 := by
            unfold unitBallCutoff
            exact min_le_left _ _
          have hcut_abs : |unitBallCutoff (d := d) x| ≤ 1 := by
            rw [abs_of_nonneg hcut_nonneg]
            exact hcut_le
          have hnorm :
              |unitBallExtension (d := d) u x| ≤ |u (inv x)| := by
            rw [unitBallExtension, unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx]
            calc
              |unitBallCutoff (d := d) x * u (inv x)|
                  = |unitBallCutoff (d := d) x| * |u (inv x)| := by rw [abs_mul]
              _ ≤ 1 * |u (inv x)| := by
                    gcongr
              _ = |u (inv x)| := by ring
          exact ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal hnorm) hp
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in unitBallInnerShell (d := d), Φ x ∂volume := by
            simpa [Φ, inv] using
              lintegral_outerShell_comp_inversion_le (d := d) (Φ := Φ)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in Metric.ball (0 : E) 1, Φ x ∂volume := by
            exact mul_le_mul_right (lintegral_mono_set
              (unitBallInnerShell_subset_ball_zero_one (d := d)))
              _
private lemma lintegral_rpow_abs_unitBallExtension_ball_two_le_local
    {p : ℝ} (hp : 0 ≤ p) {u : E → ℝ} :
    ∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume := by
  let F : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p
  let G : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  have hsphere_zero : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hball :
      ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume =
        ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
    refine lintegral_congr_ae ?_
    exact (ae_restrict_iff' measurableSet_ball).2 <| Filter.Eventually.of_forall <| fun x hx => by
      simp [F, G, unitBallExtension_eq_of_mem_ball (d := d) hx]
  calc
    ∫⁻ x in Metric.ball (0 : E) 2, F x ∂volume
        = ∫⁻ x in (Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d)) ∪ Metric.sphere (0 : E) 1,
            F x ∂volume := by
              rw [ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere (d := d)]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume +
          ∫⁻ x in Metric.sphere (0 : E) 1, F x ∂volume := by
            rw [lintegral_union Metric.isClosed_sphere.measurableSet
              (disjoint_ball_zero_one_outerShell_union_sphere (d := d))]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume := by
          rw [setLIntegral_measure_zero _ _ hsphere_zero, add_zero]
    _ = ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume +
          ∫⁻ x in unitBallOuterShell (d := d), F x ∂volume := by
            rw [lintegral_union measurableSet_unitBallOuterShell
              (disjoint_ball_zero_one_outerShell (d := d))]
    _ ≤ ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
              rw [hball]
              gcongr
              exact lintegral_rpow_abs_unitBallExtension_outerShell_le (d := d) hp
    _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
          ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
          ring
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 0 < p) {u v : E → ℝ} :
    ∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume := by
  have hsupport :
      (fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p) =
        (Metric.ball (0 : E) 2).indicator
          (fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x -
            unitBallExtension (d := d) v x|) ^ p) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : E) 2
    · simp [hx]
    · have hnorm : 2 ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hu0 : unitBallExtension (d := d) u x = 0 :=
        unitBallExtension_eq_zero_of_two_le_norm (d := d) (u := u) hnorm
      have hv0 : unitBallExtension (d := d) v x = 0 :=
        unitBallExtension_eq_zero_of_two_le_norm (d := d) (u := v) hnorm
      simp [hx, hu0, hv0, hp]
  calc
    ∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p ∂volume
        = ∫⁻ x, (Metric.ball (0 : E) 2).indicator
            (fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x -
              unitBallExtension (d := d) v x|) ^ p) x ∂volume := by
          simpa using congrArg (fun g : E → ℝ≥0∞ => ∫⁻ x, g x ∂volume) hsupport
    _ = ∫⁻ x in Metric.ball (0 : E) 2,
          (ENNReal.ofReal |unitBallExtension (d := d) u x -
            unitBallExtension (d := d) v x|) ^ p ∂volume := by
          exact MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet _
    _ ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
          ∫⁻ x in Metric.ball (0 : E) 1,
            (ENNReal.ofReal |u x - v x|) ^ p ∂volume := by
          simpa [unitBallExtension_sub (d := d) u v] using
            lintegral_rpow_abs_unitBallExtension_ball_two_le_local (d := d) hp.le
              (u := fun x => u x - v x)
end DeGiorgi
