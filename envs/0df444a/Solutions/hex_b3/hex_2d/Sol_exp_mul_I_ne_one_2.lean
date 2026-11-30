-- Prove2me | solution 2 for exp_mul_I_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:22:28.041131+00:00
-- url     : https://prove2.me/submissions/2ab5e66d-9345-41ae-8a08-a5a894cb775f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_67.hex_99.Thm_exp_mul_I_injOn_Ico

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
theorem _root_.solution {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) : exp (θ * I) ≠ 1 := by
  intro h
  have := exp_mul_I_injOn_Ico 0 (show θ ∈ Ico 0 (0 + 2 * Real.pi) from ⟨h0.le, by linarith⟩)
    (show (0 : ℝ) ∈ Ico 0 (0 + 2 * Real.pi) from ⟨le_rfl, by linarith [Real.pi_pos]⟩)
    (by simpa using h)
  linarith
