-- Prove2me | solution 1 for Sublemma.MO.mo_202874
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:29.765147+00:00
-- url     : https://prove2.me/submissions/63fa8f76-c5fc-4805-8f47-f919b30803a9

import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

private theorem norm_diag {N : ℕ} (a : Fin N → ℂ)
    (h : Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) : ‖a i‖ = 1 := by
  have h1 := (Matrix.mem_unitaryGroup_iff'.1 h)
  have h2 := congrFun (congrFun h1 i) i
  simp [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply] at h2
  have h3 := congrArg (fun z : ℂ => ‖z‖) h2
  simp only [norm_mul, RCLike.norm_conj, norm_one] at h3
  have : ‖a i‖ ^ 2 = 1 := by rw [sq]; exact h3
  have h0 : 0 ≤ ‖a i‖ := norm_nonneg _
  nlinarith

theorem solution : ∀ (N : ℕ) (a b : Fin N → ℂ) (U : Matrix (Fin N) (Fin N) ℂ),
    U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ →
    (Matrix.diagonal a * U * Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
    ∀ i j, ‖(Matrix.diagonal a * U * Matrix.diagonal b) i j‖ = ‖U i j‖ := by
  intro N a b U hU ha hb
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hU) hb, ?_⟩
  intro i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul,
    norm_diag a ha, norm_diag b hb]
