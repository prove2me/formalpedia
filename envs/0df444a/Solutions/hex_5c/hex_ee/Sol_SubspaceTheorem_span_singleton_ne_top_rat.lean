-- Prove2me | solution 1 for SubspaceTheorem.span_singleton_ne_top_rat
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T11:00:07.024408+00:00
-- url     : https://prove2.me/submissions/9b43cda7-5ee8-42c2-b335-d2cbb4755886

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

-- Target: SubspaceTheorem.span_singleton_ne_top_rat (5ceebeef-3b22-5de5-b203-9351ee1e66e5)
theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (v : Fin n → ℚ) (hv : v ≠ 0) :
    Submodule.span ℚ {v} ≠ ⊤ := by
  have _ := hv
  intro htop
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h0 : Pi.single i0 (1 : ℚ) ∈ Submodule.span ℚ ({v} : Set (Fin n → ℚ)) := by
    rw [htop]; trivial
  have h1 : Pi.single i1 (1 : ℚ) ∈ Submodule.span ℚ ({v} : Set (Fin n → ℚ)) := by
    rw [htop]; trivial
  rw [Submodule.mem_span_singleton] at h0 h1
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨c1, hc1⟩ := h1
  have hv0 : c0 * v i0 = 1 := by
    have := congr_fun hc0 i0
    simpa [Pi.single_apply] using this
  have hv1 : c1 * v i0 = 0 := by
    have := congr_fun hc1 i0
    simpa [Pi.single_apply, hi01.symm] using this
  have hv2 : c1 * v i1 = 1 := by
    have := congr_fun hc1 i1
    simpa [Pi.single_apply] using this
  have hv0_ne : v i0 ≠ 0 := fun h => by simp [h] at hv0
  have hc1_eq : c1 = 0 := (mul_eq_zero.mp hv1).resolve_right hv0_ne
  simp [hc1_eq] at hv2
