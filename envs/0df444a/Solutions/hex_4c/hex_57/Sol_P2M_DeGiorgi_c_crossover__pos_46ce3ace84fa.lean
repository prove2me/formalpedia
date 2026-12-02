-- Prove2me | solution 1 for P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:22.110547+00:00
-- url     : https://prove2.me/submissions/685fb5c7-e641-4a76-88dc-0d149262b274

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
private theorem c_crossover_bmo_scale_nonneg : 0 ≤ c_crossover_bmo_scale d := by
  let B1 : Set E := Metric.ball (0 : E) 1
  have hvol_pos : 0 < volume.real B1 := by
    exact ENNReal.toReal_pos
      (measure_ball_pos (μ := volume) (0 : E) (by norm_num : (0 : ℝ) < 1)).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := (1 : ℝ))).ne
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hCp_nonneg : 0 ≤ C_poinc_val d := le_of_lt (C_poinc_val_pos (d := d) hd_pos)
  unfold c_crossover_bmo_scale
  have h1 : 0 ≤ (volume.real B1) ^ (-(1 / 2 : ℝ)) := by
    exact Real.rpow_nonneg hvol_pos.le _
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
    exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _
  have h3 : 0 ≤ 8 * (Mst : ℝ) * (volume.real B1) ^ ((1 : ℝ) / 2) := by
    refine mul_nonneg ?_ ?_
    · positivity
    · exact Real.rpow_nonneg hvol_pos.le _
  have hleft_nonneg :
      0 ≤ ((volume.real B1) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) := by
    exact mul_nonneg h1 hCp_nonneg
  have hfirst_nonneg :
      0 ≤
        ((volume.real B1) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) *
          (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
    exact mul_nonneg hleft_nonneg h2
  have htotal_nonneg :
      0 ≤
        (((volume.real B1) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) *
          (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2)) *
          (8 * (Mst : ℝ) * (volume.real B1) ^ ((1 : ℝ) / 2)) := by
    exact mul_nonneg hfirst_nonneg h3
  simpa [c_crossover_bmo_scale, B1, mul_assoc] using htotal_nonneg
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
theorem _root_.solution : 0 < c_crossover' (d := d) := by
  unfold c_crossover'
  have hbmo_nonneg : 0 ≤ c_crossover_bmo_scale d := c_crossover_bmo_scale_nonneg (d := d)
  have hCJN_nonneg : 0 ≤ C_JN d := (C_JN_pos d).le
  have hden_pos : 0 < 2 * C_JN d * c_crossover_bmo_scale d + 1 := by
    nlinarith
  simpa [one_div] using (inv_pos.mpr hden_pos)
end DeGiorgi
