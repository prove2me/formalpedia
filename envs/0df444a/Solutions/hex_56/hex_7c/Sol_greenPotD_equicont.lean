-- Prove2me | solution 1 for greenPotD_equicont
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:28.248622+00:00
-- url     : https://prove2.me/submissions/faa875ec-7493-43d3-9abf-3c1b06acdf2a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_d9.hex_c6.Thm_greenPotD_diff_le
public import Theorems.hex_a3.hex_8c.Thm_diskGreen_L2_continuous


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 ≤ B) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - w₀‖ < δ → ∀ h : ℂ → ℝ, MemLp h 2 (volume.restrict (ball (0 : ℂ) 1)) →
      ∫ η in ball (0 : ℂ) 1, h η ^ 2 ≤ B ^ 2 → |greenPotD h w - greenPotD h w₀| < ε := by
  set ε' := (ε / (B + 1)) ^ 2
  obtain ⟨δ, hδ, hδε⟩ := diskGreen_L2_continuous hw₀ (show 0 < ε' by positivity)
  refine ⟨δ, hδ, fun w hw hww₀ h hh hhB => ?_⟩
  refine (greenPotD_diff_le hh hw hw₀).trans_lt ?_
  have h1 : √(∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreen w₀ η) ^ 2) ≤ ε / (B + 1) := by
    rw [show ε / (B + 1) = √ε' by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (hδε w hw hww₀)
  have h2 : √(∫ η in ball (0 : ℂ) 1, h η ^ 2) ≤ B := by
    rw [show B = √(B ^ 2) by rw [Real.sqrt_sq hB]]; exact Real.sqrt_le_sqrt hhB
  calc _ ≤ ε / (B + 1) * B := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
