-- Prove2me | solution 1 for DeGiorgi.one_sub_moserDecayAlpha_le_two_rpow_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:48.136234+00:00
-- url     : https://prove2.me/submissions/d819a4e3-f8fe-4976-889d-122f05d72296

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_6b.hex_b7.Thm_DeGiorgi_moserDecayAlpha_pos
import Theorems.hex_4d.hex_70.Thm_DeGiorgi_moserDecayAlpha_le_one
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    1 - moserDecayAlpha A ≤ (1 / 2 : ℝ) ^ moserDecayAlpha A := by
  let α : ℝ := moserDecayAlpha A
  have hα_pos : 0 < α := by
    simpa [α] using moserDecayAlpha_pos (d := d) A
  have hα_le : α ≤ 1 := by
    simpa [α] using moserDecayAlpha_le_one (d := d) hd A
  have hlog_two_le_one : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at this ⊢
    linarith
  have hneg_le : -α ≤ -α * Real.log 2 := by
    nlinarith
  have hlin : 1 - α ≤ Real.exp (-α) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (Real.add_one_le_exp (-α))
  have hexp_mono : Real.exp (-α) ≤ Real.exp (-α * Real.log 2) := by
    exact Real.exp_le_exp.mpr hneg_le
  calc
    1 - moserDecayAlpha A = 1 - α := by rfl
    _ ≤ Real.exp (-α) := hlin
    _ ≤ Real.exp (-α * Real.log 2) := hexp_mono
    _ = (1 / 2 : ℝ) ^ α := by
          rw [Real.rpow_def_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
          congr 1
          have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
            rw [show (1 / 2 : ℝ) = ((2 : ℝ)⁻¹) by norm_num, Real.log_inv]
          rw [hlog_half]
          ring
    _ = (1 / 2 : ℝ) ^ moserDecayAlpha A := by rfl
end DeGiorgi
