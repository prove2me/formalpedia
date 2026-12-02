-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.step_phase_axis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:37.369793+00:00
-- url     : https://prove2.me/submissions/e381de4c-fa59-4a36-a064-100bb4649c6f

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_4a.hex_cf.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_rotation
public import Theorems.hex_2f.hex_32.Thm_UnitaryProducts_PaperProof_Spin_step_axis_coordinates
public import Theorems.hex_6d.hex_c2.Thm_UnitaryProducts_PaperProof_Spin_step_closed
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω ε : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π)
    (hc : 0 < Real.cos ε) :
    step ω ε = evol (angleAxis (stepAngle ω ε)) (stepPhase ω ε) := by
  have hs : 0 < Real.sin (ω / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hprod : |Real.cos (ω / 2) * Real.cos ε| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcos : Real.cos (stepPhase ω ε) = Real.cos (ω / 2) * Real.cos ε :=
    Real.cos_arccos (abs_le.mp hprod).1 (abs_le.mp hprod).2
  have hrad : (Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2 =
      1 - (Real.cos (ω / 2) * Real.cos ε) ^ 2 := by
    linear_combination (Real.cos ε) ^ 2 * Real.cos_sq_add_sin_sq (ω / 2) +
      Real.cos_sq_add_sin_sq ε
  have hsin : Real.sin (stepPhase ω ε) =
      Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) := by
    rw [stepPhase, Real.sin_arccos, hrad]
  obtain ⟨hca, hsa⟩ := step_axis_coordinates hs hc
  have hr : Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos hs hc)) (sq_nonneg _))).ne'
  rw [step_closed, angleAxis_rotation, hcos, hsin, angleAxis, xz, hca, hsa]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
  have hrc : (Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hr
  generalize hrdef : (Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) : ℂ) = r at *
  field_simp [hrc]
  ring
end UnitaryProducts.PaperProof.Spin
