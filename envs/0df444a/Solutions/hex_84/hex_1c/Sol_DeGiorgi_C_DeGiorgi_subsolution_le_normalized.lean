-- Prove2me | solution 1 for DeGiorgi.C_DeGiorgi_subsolution_le_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:36:24.072126+00:00
-- url     : https://prove2.me/submissions/0549a7b1-e1fb-4a93-92fe-b6fd691c9a4a

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_a4.hex_f4.Thm_DeGiorgi_C_DeGiorgiSmallness_mono
import Theorems.hex_c3.hex_5c.Thm_DeGiorgi_C_DeGiorgiSmallness_mul_right
import Theorems.hex_f5.hex_44.Thm_DeGiorgi_K_DeGiorgi_subsolution_pos
import Theorems.hex_b0.hex_c7.Thm_DeGiorgi_K_DeGiorgi_subsolution_normalized_pos
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    C_DeGiorgi_subsolution d A.1 ≤
      C_DeGiorgi_subsolution_normalized d * A.1.Λ ^ ((d : ℝ) / 4) := by
  let c : ℝ := (C_gns d 2) ^ 2 * (8 * (2 * (Mst : ℝ)) ^ 2)
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  have hΛ_ge_one : 1 ≤ A.1.Λ := by
    simpa [A.2] using A.1.hΛ
  have hratio_eq : ellipticityRatio A.1 = A.1.Λ := by
    exact NormalizedEllipticCoeff.ellipticityRatio_eq_Λ (A := A)
  have hK_formula :
      K_DeGiorgi_subsolution d A.1 = c * (A.1.Λ + 1) + 1 := by
    rw [K_DeGiorgi_subsolution, hratio_eq]
    dsimp [c]
    ring
  have hK0_formula :
      K_DeGiorgi_subsolution_normalized d = 2 * c + 1 := by
    rw [K_DeGiorgi_subsolution_normalized]
    dsimp [c]
    ring
  have hK_le :
      K_DeGiorgi_subsolution d A.1 ≤
        K_DeGiorgi_subsolution_normalized d * A.1.Λ := by
    rw [hK_formula, hK0_formula]
    nlinarith
  have hmono :
      C_DeGiorgi_subsolution d A.1 ≤
        C_DeGiorgiSmallness d (K_DeGiorgi_subsolution_normalized d * A.1.Λ) := by
    rw [C_DeGiorgi_subsolution]
    exact C_DeGiorgiSmallness_mono (d := d)
      (K_DeGiorgi_subsolution_pos (d := d) A.1).le hK_le
  calc
    C_DeGiorgi_subsolution d A.1 ≤
        C_DeGiorgiSmallness d (K_DeGiorgi_subsolution_normalized d * A.1.Λ) := hmono
    _ = C_DeGiorgi_subsolution_normalized d * A.1.Λ ^ ((d : ℝ) / 4) := by
        rw [C_DeGiorgi_subsolution_normalized]
        exact C_DeGiorgiSmallness_mul_right (d := d)
          (K_DeGiorgi_subsolution_normalized_pos (d := d)).le A.1.Λ_nonneg
end DeGiorgi
