-- Prove2me | solution 1 for DeGiorgi.c_crossover_mul_bmo_le_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:35:56.700383+00:00
-- url     : https://prove2.me/submissions/f91bfbd4-9064-40f5-bd12-c93d32064147

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_7d.hex_e9.Thm_DeGiorgi_crossover_bmo_scale_nonneg
import Theorems.hex_d6.hex_26.Thm_DeGiorgi_C_JN_pos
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) * C_JN d *
        (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) ≤
      1 / 2 := by
  have hΛpos : 0 < A.1.Λ ^ ((1 : ℝ) / 2) := by
    have hΛge : 1 ≤ A.1.Λ := by
      have := A.1.hΛ
      rw [A.2] at this
      simpa using this
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hΛge) _
  have hcancel :
      (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) *
          (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) =
        c_crossover' d * c_crossover_bmo_scale d := by
    field_simp [hΛpos.ne']
  have hscale_nonneg : 0 ≤ c_crossover_bmo_scale d := crossover_bmo_scale_nonneg (d := d)
  have hCJN_nonneg : 0 ≤ C_JN d := (C_JN_pos d).le
  calc
    (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) * C_JN d *
        (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2))
        = c_crossover' d * C_JN d * c_crossover_bmo_scale d := by
            calc
              (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) * C_JN d *
                  (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2))
                  = C_JN d *
                      ((c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) *
                        (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2))) := by
                          ring
              _ = C_JN d * (c_crossover' d * c_crossover_bmo_scale d) := by rw [hcancel]
              _ = c_crossover' d * C_JN d * c_crossover_bmo_scale d := by ring
    _ = (C_JN d * c_crossover_bmo_scale d) /
          (2 * C_JN d * c_crossover_bmo_scale d + 1) := by
            unfold c_crossover'
            field_simp
    _ ≤ 1 / 2 := by
          let X : ℝ := C_JN d * c_crossover_bmo_scale d
          have hX_nonneg : 0 ≤ X := by
            dsimp [X]
            exact mul_nonneg hCJN_nonneg hscale_nonneg
          have hden_pos : 0 < 2 * X + 1 := by
            nlinarith
          have haux : X / (2 * X + 1) ≤ 1 / 2 := by
            rw [div_le_iff₀ hden_pos]
            nlinarith
          simpa [X, mul_assoc, mul_left_comm, mul_comm] using haux
end DeGiorgi
