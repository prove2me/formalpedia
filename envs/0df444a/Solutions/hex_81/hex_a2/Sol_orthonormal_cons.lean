-- Prove2me | solution 1 for orthonormal_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:12:14.816665+00:00
-- url     : https://prove2.me/submissions/ee9739e1-ad27-4450-ab24-f97440e5977b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {n : ℕ} {v : Fin n → E} (hv : Orthonormal ℂ v) {z : E} (hz : ‖z‖ = 1)
    (hzv : ∀ i, ⟪v i, z⟫_ℂ = 0) : Orthonormal ℂ (Fin.cons z v : Fin (n + 1) → E) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [inner_self_eq_norm_sq_to_K, hz]
  · simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← inner_conj_symm, hzv j]; simp [(Fin.succ_ne_zero j).symm]
  · simp [hzv i, Fin.succ_ne_zero i]
  · simp [hv i j]
