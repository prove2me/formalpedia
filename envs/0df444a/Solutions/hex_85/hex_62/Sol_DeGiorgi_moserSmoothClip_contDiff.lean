-- Prove2me | solution 1 for DeGiorgi.moserSmoothClip_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:34.288152+00:00
-- url     : https://prove2.me/submissions/a7a2246c-d0e5-4930-9aed-446328571e2f

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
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
namespace DeGiorgi
theorem _root_.solution {ε N : ℝ} (_hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (moserSmoothClip ε N) := by
  have hσ₀ :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition (t / ε)) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / ε) := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => ε⁻¹).mul contDiff_id)
    exact Real.smoothTransition.contDiff.comp hlin
  have hσ₁ :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition (N + 1 - t)) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => N + 1 - t) := by
      simpa using
        ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => N + 1).sub contDiff_id)
    exact Real.smoothTransition.contDiff.comp hlin
  exact ((contDiff_id.mul hσ₀).mul hσ₁).add
    (contDiff_const.mul (contDiff_const.sub hσ₁))
end DeGiorgi
