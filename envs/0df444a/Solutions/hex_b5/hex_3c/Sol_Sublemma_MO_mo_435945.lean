-- Prove2me | solution 1 for Sublemma.MO.mo_435945
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:17:03.040285+00:00
-- url     : https://prove2.me/submissions/6ed7ade8-a04a-4ad9-a829-41301f6645df

import Mathlib

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Matrix

-- The trace suffices to bound the largest eigenvalue from below.
private theorem trace_bound {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.IsHermitian) :
    M.trace.re ≤ 2 * (⨆ i, h.eigenvalues i) := by
  have h0 := le_ciSup (Finite.bddAbove_range h.eigenvalues) (0 : Fin 2)
  have h1 := le_ciSup (Finite.bddAbove_range h.eigenvalues) (1 : Fin 2)
  rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
  change h.eigenvalues 0 + h.eigenvalues 1 ≤ 2 * iSup h.eigenvalues
  linarith

theorem solution : ¬ (∀ n : ℕ, ∃ C : ℝ, ∀ (A H : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hH : H.PosSemidef), A ≠ 0 → H ≠ 0 →
    (A.trace + H.trace - 2 * (CFC.sqrt (CFC.sqrt A * H * CFC.sqrt A)).trace).re ≤
      C * (∑ i, ∑ j, ‖(A - H) i j‖ ^ 2) /
        min (⨆ i, hA.isHermitian.eigenvalues i) (⨆ i, hH.isHermitian.eigenvalues i)) := by
  intro claim
  obtain ⟨C, hC⟩ := claim 2
  let t : ℝ := |C| + 2
  have ht : 0 < t := by unfold t; positivity
  have htC : 2 * C < t * t := by
    unfold t
    nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg |C|]
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(t : ℂ), 0]
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![((t*t : ℝ) : ℂ), 0]
  let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![((t*t : ℝ) : ℂ), 1]
  have hB : B.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [ht.le]
  have hA : A.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [-Complex.ofReal_mul, mul_self_nonneg]
  have hH : H.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [-Complex.ofReal_mul, mul_self_nonneg]
  have ta : A.trace.re = t*t := by simp [A]
  have th : H.trace.re = t*t+1 := by simp [H]
  have an : A ≠ 0 := by intro e; rw [e] at ta; simp [ht.ne'] at ta
  have hn : H ≠ 0 := by intro e; rw [e] at th; simp at th; nlinarith
  have sqB : B * B = A := by
    unfold B A
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  have root : CFC.sqrt A = B := sqB ▸ CFC.sqrt_mul_self B hB.nonneg
  have prod : B * H * B = A * A := by
    unfold A H B
    simp only [diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
    ring
  have dist : (∑ i, ∑ j, ‖(A-H) i j‖ ^ 2) = 1 := by
    simp [A, H, Fin.sum_univ_two, diagonal_apply]
  have h := hC A H hA hH an hn
  rw [root, prod, CFC.sqrt_mul_self A hA.nonneg, dist, mul_one] at h
  have lhs : (A.trace + H.trace - 2 * A.trace).re = 1 := by
    rw [two_mul, Complex.sub_re, Complex.add_re, Complex.add_re, ta, th]
    ring
  rw [lhs] at h
  let D := min (⨆ i, hA.isHermitian.eigenvalues i) (⨆ i, hH.isHermitian.eigenvalues i)
  have lo : t*t/2 ≤ D := by
    apply le_min
    · linarith [trace_bound hA.isHermitian]
    · linarith [trace_bound hH.isHermitian]
  have pos : 0 < D := lt_of_lt_of_le (by positivity) lo
  linarith [(le_div_iff₀ pos).mp h]
