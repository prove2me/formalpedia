-- Prove2me | solution 1 for eigenvalues_mul_le_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:19.497135+00:00
-- url     : https://prove2.me/submissions/b95b64d5-bc96-4f39-ace0-78f4ffd48484

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d5.hex_c4.Thm_re_inner_eq_sum_of_eigenbasis

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
theorem _root_.solution (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n)
    (x : F) (hx : ∀ j : Fin n, k < j → ⟪hT.eigenvectorBasis hn j, x⟫_ℂ = 0) :
    hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  have hq := re_inner_eq_sum_of_eigenbasis hT (hT.eigenvectorBasis hn) (hT.eigenvalues hn)
    (fun i => by simp) x
  rw [hq, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt j k with hj | hj
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hj) (by positivity)
  · simp [hx j hj]
