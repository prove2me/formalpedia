-- Prove2me | solution 1 for DeGiorgi.abs_halfSubballAverage_sub_ballAverage_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:16.819502+00:00
-- url     : https://prove2.me/submissions/74c47658-1604-4800-998f-361b4bf2c0fe

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_2d.hex_bf.Thm_DeGiorgi_volumeReal_ball_eq


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x c : E} {r : ℝ}
    (hr : 0 < r)
    (hsub : Metric.ball c (r / 2) ⊆ Metric.ball x r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball c (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
        ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
  let S : Set E := Metric.ball c (r / 2)
  let B : Set E := Metric.ball x r
  let avg : ℝ := ⨍ w in B, u w ∂volume
  have hSfin : volume S ≠ ∞ := by
    simpa [S] using (measure_ball_lt_top (μ := volume) (x := c) (r := r / 2)).ne
  have hBfin : volume B ≠ ∞ := by
    simpa [B] using (measure_ball_lt_top (μ := volume) (x := x) (r := r)).ne
  have hS0 : volume S ≠ 0 := by
    simpa [S] using (measure_ball_pos (μ := volume) c (by positivity)).ne'
  have hB0 : volume B ≠ 0 := by
    simpa [B] using (measure_ball_pos (μ := volume) x hr).ne'
  have hSreal0 : volume.real S ≠ 0 := (MeasureTheory.measureReal_ne_zero_iff hSfin).2 hS0
  have hBreal0 : volume.real B ≠ 0 := (MeasureTheory.measureReal_ne_zero_iff hBfin).2 hB0
  have huS_int : IntegrableOn u S volume := hu_int.mono_set hsub
  have hdiff :
      (⨍ z in S, u z ∂volume) - avg = ⨍ z in S, (u z - avg) ∂volume := by
    rw [MeasureTheory.setAverage_eq (μ := volume) (f := u) (s := S),
      MeasureTheory.setAverage_eq (μ := volume) (f := fun z => u z - avg) (s := S)]
    rw [integral_sub huS_int (integrableOn_const hSfin),
      MeasureTheory.setIntegral_const avg]
    simp [smul_eq_mul]
    field_simp [hSreal0]
  have hnorm :
      |⨍ z in S, (u z - avg) ∂volume|
        ≤ ⨍ z in S, |u z - avg| ∂volume := by
    have hnorm' :
        |∫ z in S, (u z - avg) ∂volume| ≤ ∫ z in S, |u z - avg| ∂volume := by
      simpa [Real.norm_eq_abs, avg] using
        (norm_integral_le_integral_norm (fun z => u z - avg) :
          ‖∫ z in S, (u z - avg) ∂volume‖ ≤ ∫ z in S, ‖u z - avg‖ ∂volume)
    have hSreal_inv_nonneg : 0 ≤ (volume.real S)⁻¹ := by positivity
    have hnorm'' := mul_le_mul_of_nonneg_left hnorm' hSreal_inv_nonneg
    calc
      |⨍ z in S, (u z - avg) ∂volume|
          = (volume.real S)⁻¹ * |∫ z in S, (u z - avg) ∂volume| := by
              rw [MeasureTheory.setAverage_eq, smul_eq_mul, abs_mul, abs_inv,
                abs_of_nonneg MeasureTheory.measureReal_nonneg]
      _ ≤ (volume.real S)⁻¹ * ∫ z in S, |u z - avg| ∂volume := hnorm''
      _ = ⨍ z in S, |u z - avg| ∂volume := by
            rw [MeasureTheory.setAverage_eq, smul_eq_mul]
  have habsB_int : IntegrableOn (fun z => |u z - avg|) B volume := by
    simpa [IntegrableOn, Real.norm_eq_abs, avg] using (hu_int.sub (integrableOn_const hBfin)).norm
  have hmono :
      ∫ z in S, |u z - avg| ∂volume ≤ ∫ z in B, |u z - avg| ∂volume := by
    exact MeasureTheory.setIntegral_mono_set habsB_int
      (Filter.Eventually.of_forall fun z => abs_nonneg (u z - avg))
      (Filter.Eventually.of_forall hsub)
  have hvol :
      volume.real B = (2 : ℝ) ^ d * volume.real S := by
    rw [show B = Metric.ball x r by rfl, show S = Metric.ball c (r / 2) by rfl]
    rw [volumeReal_ball_eq x hr, volumeReal_ball_eq c (by positivity)]
    have hr_eq : r ^ d = ((2 : ℝ) * (r / 2)) ^ d := by
      congr 1
      ring
    rw [hr_eq, mul_pow]
    ring
  calc
    |⨍ z in S, u z ∂volume - avg|
        = |⨍ z in S, (u z - avg) ∂volume| := by rw [hdiff]
    _ ≤ ⨍ z in S, |u z - avg| ∂volume := hnorm
    _ = (volume.real S)⁻¹ * ∫ z in S, |u z - avg| ∂volume := by
      rw [MeasureTheory.setAverage_eq (μ := volume) (f := fun z => |u z - avg|) (s := S), smul_eq_mul]
    _ ≤ (volume.real S)⁻¹ * ∫ z in B, |u z - avg| ∂volume := by
      gcongr
    _ = (2 : ℝ) ^ d * ((volume.real B)⁻¹ * ∫ z in B, |u z - avg| ∂volume) := by
      rw [hvol]
      field_simp [hSreal0, hBreal0]
    _ = (2 : ℝ) ^ d * ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
      simp [B, avg, MeasureTheory.setAverage_eq, smul_eq_mul]
end DeGiorgi
