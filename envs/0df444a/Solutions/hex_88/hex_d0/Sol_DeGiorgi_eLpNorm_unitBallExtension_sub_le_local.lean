-- Prove2me | solution 1 for DeGiorgi.eLpNorm_unitBallExtension_sub_le_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:14:20.001412+00:00
-- url     : https://prove2.me/submissions/226a03f5-0d49-49ba-8a5a-0d97ec7337fa

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_ca.hex_20.Thm_DeGiorgi_lintegral_rpow_norm_eq_eLpNorm_pow
import Theorems.hex_7a.hex_0f.Thm_DeGiorgi_lintegral_rpow_abs_unitBallExtension_sub_le_local
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem eLpNorm_le_of_lintegral_rpow_ofReal_le_generic
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → F} {A : ℝ≥0∞}
    (hA : ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ ≤ A) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ A ^ (1 / p) := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hptop : (ENNReal.ofReal p) ≠ ∞ := by
    simp
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  have hp_nonneg : 0 ≤ 1 / p := by
    positivity
  simpa [ENNReal.toReal_ofReal (le_of_lt hp)] using ENNReal.rpow_le_rpow hA hp_nonneg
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
    {p : ℝ} (hp : 1 < p) {u v : E → ℝ} :
    eLpNorm (fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
      (ENNReal.ofReal p) volume
      ≤
    (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
      eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  have hp0 : 0 < p := by linarith
  have hInt :=
    lintegral_rpow_abs_unitBallExtension_sub_le_local (d := d) (p := p) hp0 (u := u) (v := v)
  calc
    eLpNorm (fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
        (ENNReal.ofReal p) volume
      ≤ ((1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume) ^ (1 / p) := by
            simpa [Real.norm_eq_abs] using
              (eLpNorm_le_of_lintegral_rpow_ofReal_le_generic (α := E) (F := ℝ)
                (f := fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
                hp0 hInt)
    _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
          eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : E) 1)) := by
          have hAbs :
              (fun x => (ENNReal.ofReal |u x - v x|) ^ p) =
                (fun x => (ENNReal.ofReal ‖u x - v x‖) ^ p) := by
            funext x
            simp [Real.norm_eq_abs]
          have hPow :=
            lintegral_rpow_norm_eq_eLpNorm_pow (μ := volume.restrict (Metric.ball (0 : E) 1))
              (p := p) hp0 (f := fun x => u x - v x)
          rw [hAbs, hPow]
          have hMul :
              ((1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
                  eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                    (volume.restrict (Metric.ball (0 : E) 1)) ^ p) ^ (1 / p) =
                (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
                  (eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                    (volume.restrict (Metric.ball (0 : E) 1)) ^ p) ^ (1 / p) := by
            exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
          rw [hMul]
          have hPowCancel :
              (eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball (0 : E) 1)) ^ p) ^ (1 / p) =
                eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                  (volume.restrict (Metric.ball (0 : E) 1)) := by
            rw [← ENNReal.rpow_mul, mul_comm, one_div, inv_mul_cancel₀ hp0.ne',
              ENNReal.rpow_one]
          rw [hPowCancel]
end DeGiorgi
