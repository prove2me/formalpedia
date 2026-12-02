-- Prove2me | solution 1 for UnitaryProducts.Paper.unit_step_comparison_sharp_in_T
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:21.752269+00:00
-- url     : https://prove2.me/submissions/f11ea226-eb36-4886-88f0-4f17c1721239

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Theorems.hex_51.hex_85.Thm_UnitaryProducts_Paper_unit_step_comparison_exact_of_sharpFamily

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Prose
namespace UnitaryProducts.Paper
theorem _root_.solution {N : ℕ} (hN : 0 < N) {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / N)) U 0 N) :
    ‖(unitProduct (fun s ↦ ((N : ℝ) / N) • sharpFamily s) N).1 -
        UnitaryProducts.evol (sharpFamily 1) (-(N / (2 * N))) * U N *
          UnitaryProducts.evol (sharpFamily 0) (N / (2 * N))‖ = 2 * Real.sin (1 / (12 * N)) ∧
    1 / (7 * N) ≤ 2 * Real.sin (1 / (12 * N)) ∧
    ‖(unitProduct (fun s ↦ ((N : ℝ) / N) • sharpFamily s) N).1 - U N‖ =
      2 * Real.sin (1 / 4 - 1 / (12 * N)) ∧
    1 / 4 ≤ 2 * Real.sin (1 / 4 - 1 / (12 * N)) ∧
    2 * Real.sin (1 / 6) ≤ 2 * Real.sin (1 / 4 - 1 / (12 * N)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨e1, e2⟩ := unit_step_comparison_exact_of_sharpFamily hNpos hN hU
  have hx : (N : ℝ) / (12 * N ^ 2) = 1 / (12 * N) := by field_simp
  have hy : (N : ℝ) / (4 * N) - N / (12 * N ^ 2) = 1 / 4 - 1 / (12 * N) := by field_simp
  -- x = 1/(12N) ∈ (0, 1/12].
  have hx0 : 0 < 1 / (12 * (N : ℝ)) := by positivity
  have hx1 : 1 / (12 * (N : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  -- y = 1/4 - 1/(12N) ∈ [1/6, 1/4].
  have hy0 : 1 / 6 ≤ 1 / 4 - 1 / (12 * (N : ℝ)) := by linarith
  have hy1 : 1 / 4 - 1 / (12 * (N : ℝ)) ≤ 1 / 4 := by linarith
  have hsx : 1 / (12 * (N : ℝ)) - (1 / (12 * (N : ℝ))) ^ 3 / 4 < Real.sin (1 / (12 * N)) := by
    have h6 := Real.sin_gt_sub_cube hx0
    have hp : 0 ≤ (1 / (12 * (N : ℝ))) ^ 3 := by positivity
    linarith
  have hsy : 1 / 4 - 1 / (12 * (N : ℝ)) - (1 / 4 - 1 / (12 * (N : ℝ))) ^ 3 / 4 <
      Real.sin (1 / 4 - 1 / (12 * N)) := by
    have hypos : 0 < 1 / 4 - 1 / (12 * (N : ℝ)) := by linarith
    have h6 := Real.sin_gt_sub_cube hypos
    have hp : 0 ≤ (1 / 4 - 1 / (12 * (N : ℝ))) ^ 3 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, hx, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_gt_three]))]
  · -- 2 sin x > 2x - x³/2 ≥ 12x/7 = 1/(7N), as x² ≤ 1/144.
    have hsq : (1 / (12 * (N : ℝ))) ^ 2 ≤ 1 / 144 :=
      (pow_le_pow_left₀ hx0.le hx1 2).trans_eq (by norm_num)
    have hcube : (1 / (12 * (N : ℝ))) ^ 3 ≤ 1 / (12 * N) * (1 / 144) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left hsq hx0.le
    calc 1 / (7 * (N : ℝ)) = 12 / 7 * (1 / (12 * N)) := by field_simp
      _ ≤ 2 * (1 / (12 * N) - (1 / (12 * (N : ℝ))) ^ 3 / 4) := by linarith
      _ ≤ 2 * Real.sin (1 / (12 * N)) := mul_le_mul_of_nonneg_left hsx.le zero_le_two
  · rw [e2, hy, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [Real.pi_gt_three]))]
  · -- 2 sin y > 2y - y³/2 ≥ 1/3 - 1/128 > 1/4, as y ≥ 1/6 and y³ ≤ 1/64.
    have hcube : (1 / 4 - 1 / (12 * (N : ℝ))) ^ 3 ≤ 1 / 64 :=
      (pow_le_pow_left₀ (by linarith) hy1 3).trans_eq (by norm_num)
    calc (1 : ℝ) / 4 ≤ 2 * (1 / 4 - 1 / (12 * N) - (1 / 4 - 1 / (12 * (N : ℝ))) ^ 3 / 4) := by
          linarith
      _ ≤ 2 * Real.sin (1 / 4 - 1 / (12 * N)) := mul_le_mul_of_nonneg_left hsy.le zero_le_two
  · -- sin is increasing on [-π/2, π/2], and 1/6 ≤ y ≤ 1/4.
    have hpi : (1 : ℝ) / 4 ≤ π / 2 := by linarith [Real.pi_gt_three]
    exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_gt_three]) (hy1.trans hpi) hy0) zero_le_two
end UnitaryProducts.Paper
