-- Prove2me | solution 1 for P2M_DeGiorgi_c_crossover__lt_one_8327d6e34b8a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:22.757206+00:00
-- url     : https://prove2.me/submissions/26160cdf-5569-4278-ba2d-70d10d3e1a86

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Theorems.hex_d6.hex_26.Thm_DeGiorgi_C_JN_pos
import Theorems.hex_ba.hex_d5.Thm_DeGiorgi_C_poinc_val_pos
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_4b.hex_48.Thm_DeGiorgi_smoothTransition_lipschitz
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
private theorem c_crossover_bmo_scale_pos : 0 < c_crossover_bmo_scale d := by
  let B1 : Set E := Metric.ball (0 : E) 1
  have hvol_pos : 0 < volume.real B1 := by
    exact ENNReal.toReal_pos
      (measure_ball_pos (μ := volume) (0 : E) (by norm_num : (0 : ℝ) < 1)).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := (1 : ℝ))).ne
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hCp_pos : 0 < C_poinc_val d := C_poinc_val_pos (d := d) hd_pos
  have hMst_ge_one : (1 : ℝ) ≤ (Mst : ℝ) := by
    have hLip := smoothTransition_lipschitz
    simpa using hLip.dist_le_mul 1 0
  have hMst_pos : 0 < (Mst : ℝ) := by
    linarith
  unfold c_crossover_bmo_scale
  have h1 : 0 < (volume.real B1) ^ (-(1 / 2 : ℝ)) := by
    exact Real.rpow_pos_of_pos hvol_pos _
  have h2 : 0 < (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _
  have h3 : 0 < 8 * (Mst : ℝ) * (volume.real B1) ^ ((1 : ℝ) / 2) := by
    refine mul_pos ?_ ?_
    · exact mul_pos (by positivity) hMst_pos
    · exact Real.rpow_pos_of_pos hvol_pos _
  have htotal_pos :
      0 <
        (((volume.real B1) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) *
          (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2)) *
          (8 * (Mst : ℝ) * (volume.real B1) ^ ((1 : ℝ) / 2)) := by
    exact mul_pos (mul_pos (mul_pos h1 hCp_pos) h2) h3
  simpa [c_crossover_bmo_scale, B1, mul_assoc] using htotal_pos
set_option maxHeartbeats 755000
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution : c_crossover' (d := d) < 1 := by
  unfold c_crossover'
  have hbmo_pos : 0 < c_crossover_bmo_scale d := c_crossover_bmo_scale_pos (d := d)
  have hden_gt_one : (1 : ℝ) < 2 * C_JN d * c_crossover_bmo_scale d + 1 := by
    have hCJN_pos : 0 < C_JN d := C_JN_pos d
    nlinarith
  have hlt :
      1 / (2 * C_JN d * c_crossover_bmo_scale d + 1) < 1 / 1 := by
    exact one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 1) hden_gt_one
  simpa using hlt
end DeGiorgi
