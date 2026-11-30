-- Prove2me | solution 2 for SoberonConvexBody.Tensors.mOperator_eigen_first_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:29.352481+00:00
-- url     : https://prove2.me/submissions/effd40e9-141a-4aea-a5e8-9b823989e60d

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
theorem _root_.solution
    (x : E4) (lam : Real) (hx : x 0 = 0)
    (he : mOperator x = lam • x) : x = 0  := by
  have h := fun i : Fin 4 => congrArg (fun v : SoberonConvexBody.Tensors.E4 => v.ofLp i) he
  have h0 : x 1 + x 2 + x 3 = 0 := by
    have := h 0; simpa [SoberonConvexBody.Tensors.mOperator, hx] using this
  have h1 : (1 - lam) * x 1 = 0 := by
    have : x 0 + x 1 = lam * x 1 := h 1
    rw [hx] at this; linear_combination this
  have h2 : (2 - lam) * x 2 = 0 := by
    have : x 0 + 2 * x 2 = lam * x 2 := h 2
    rw [hx] at this; linear_combination this
  have h3 : (4 - lam) * x 3 = 0 := by
    have : x 0 + 4 * x 3 = lam * x 3 := h 3
    rw [hx] at this; linear_combination this
  have key : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
    rcases mul_eq_zero.1 h1 with a | a <;> rcases mul_eq_zero.1 h2 with b | b <;> rcases mul_eq_zero.1 h3 with c | c <;>
      first
      | (exfalso; linarith)
      | exact ⟨by linarith, by linarith, by linarith⟩
  ext i
  fin_cases i
  · exact hx
  · exact key.1
  · exact key.2.1
  · exact key.2.2

