-- Prove2me | solution 1 for DeGiorgi.smooth_unitBallExtension_W1p_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:09:42.845557+00:00
-- url     : https://prove2.me/submissions/a3910ca6-e52e-4194-a399-a556a78359e3

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_57.hex_09.Thm_DeGiorgi_ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere
import Theorems.hex_3c.hex_33.Thm_DeGiorgi_disjoint_ball_zero_one_outerShell
import Theorems.hex_84.hex_49.Thm_DeGiorgi_disjoint_ball_zero_one_outerShell_union_sphere
import Theorems.hex_d8.hex_ed.Thm_DeGiorgi_fderiv_unitBallExtension_eq_of_mem_ball
import Theorems.hex_3b.hex_f6.Thm_DeGiorgi_lintegral_outerShell_comp_inversion_le
import Theorems.hex_08.hex_b0.Thm_DeGiorgi_measurableSet_unitBallOuterShell
import Theorems.hex_de.hex_0e.Thm_DeGiorgi_norm_fderiv_unitBallExtension_le_of_mem_outerShell
import Theorems.hex_21.hex_91.Thm_DeGiorgi_unitBallExtension_eq_of_mem_ball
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
private lemma lintegral_rpow_abs_unitBallExtension_ball_two_le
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
private lemma lintegral_rpow_norm_fderiv_unitBallExtension_outerShell_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
        (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
         ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  let Φu : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  let ΦDu : E → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p
  let Ψ : E → ℝ≥0∞ := fun x => (2 : ℝ≥0∞) ^ (p - 1) * (Φu x + ΦDu x)
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  have huDiff : Differentiable ℝ u := hu.differentiable_one
  have hPhiDu_m : Measurable ΦDu := by
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((hu.continuous_fderiv one_ne_zero).measurable.norm.ennreal_ofReal)
  calc
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume
      ≤ ∫⁻ x in unitBallOuterShell (d := d), Ψ (inv x) ∂volume := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' measurableSet_unitBallOuterShell]
            refine Filter.Eventually.of_forall ?_
            intro x hx
            have hpoint :
                ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖
                  ≤ ENNReal.ofReal |u (inv x)| +
                    ENNReal.ofReal ‖fderiv ℝ u (inv x)‖ := by
              have hle := norm_fderiv_unitBallExtension_le_of_mem_outerShell (d := d) huDiff hx
              exact by
                rw [← ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _)]
                exact ENNReal.ofReal_le_ofReal hle
            calc
              (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p
                  ≤ (ENNReal.ofReal |u (inv x)| + ENNReal.ofReal ‖fderiv ℝ u (inv x)‖) ^ p := by
                    exact ENNReal.rpow_le_rpow hpoint (by positivity)
              _ ≤ (2 : ℝ≥0∞) ^ (p - 1) *
                    ((ENNReal.ofReal |u (inv x)|) ^ p +
                      (ENNReal.ofReal ‖fderiv ℝ u (inv x)‖) ^ p) := by
                        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
              _ = Ψ (inv x) := by
                    simp [Ψ, Φu, ΦDu]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in unitBallInnerShell (d := d), Ψ x ∂volume := by
            simpa [Ψ, inv] using lintegral_outerShell_comp_inversion_le (d := d) (Φ := Ψ)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * ((2 : ℝ≥0∞) ^ (p - 1) *
          ∫⁻ x in unitBallInnerShell (d := d), (Φu x + ΦDu x) ∂volume) := by
            rw [lintegral_const_mul']
            simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          ∫⁻ x in unitBallInnerShell (d := d), (Φu x + ΦDu x) ∂volume := by
            ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in unitBallInnerShell (d := d), Φu x ∂volume +
           ∫⁻ x in unitBallInnerShell (d := d), ΦDu x ∂volume) := by
            congr 2
            rw [lintegral_add_right' _ hPhiDu_m.aemeasurable.restrict]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, Φu x ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, ΦDu x ∂volume) := by
            have hsum :
                ∫⁻ x in unitBallInnerShell (d := d), Φu x ∂volume +
                    ∫⁻ x in unitBallInnerShell (d := d), ΦDu x ∂volume
                  ≤ ∫⁻ x in Metric.ball (0 : E) 1, Φu x ∂volume +
                    ∫⁻ x in Metric.ball (0 : E) 1, ΦDu x ∂volume := by
              exact add_le_add
                (lintegral_mono_set (unitBallInnerShell_subset_ball_zero_one (d := d)))
                (lintegral_mono_set (unitBallInnerShell_subset_ball_zero_one (d := d)))
            gcongr
private lemma lintegral_rpow_norm_fderiv_unitBallExtension_ball_two_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  let F : E → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p
  let G : E → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p
  have hsphere_zero : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hball :
      ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume =
        ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
    refine lintegral_congr_ae ?_
    exact (ae_restrict_iff' measurableSet_ball).2 <| Filter.Eventually.of_forall <| fun x hx => by
      simp [F, G, fderiv_unitBallExtension_eq_of_mem_ball (d := d) hx]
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
    _ ≤ (∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume) +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
              rw [hball]
              gcongr
              exact lintegral_rpow_norm_fderiv_unitBallExtension_outerShell_le (d := d) hp hu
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
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume
    ∧
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  exact ⟨lintegral_rpow_abs_unitBallExtension_ball_two_le (d := d) (by linarith : 0 ≤ p),
    lintegral_rpow_norm_fderiv_unitBallExtension_ball_two_le (d := d) hp hu⟩
end DeGiorgi
