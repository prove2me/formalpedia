-- Prove2me | solution 1 for QIPBridge.hsNormSq_le_one_of_trace_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T23:52:35.154673+00:00
-- url     : https://prove2.me/submissions/b7c0b398-e4fa-4367-ac33-63e6573e40c2

import Mathlib

open scoped BigOperators ComplexOrder

/-- The squared Hilbert--Schmidt norm of a density matrix is at most one. -/
theorem solution {d : Type*} [Fintype d] [DecidableEq d] {rho : Matrix d d ℂ}
    (h : rho.PosSemidef) (htr : rho.trace = 1) :
    ∑ i, ∑ j, ‖rho i j‖ ^ 2 ≤ 1 := by
  have key : ∀ i j : d, ‖rho i j‖ ^ 2 ≤ (rho i i).re * (rho j j).re := by
    intro i j
    have hsub : (rho.submatrix ![i, j] ![i, j]).PosSemidef := h.submatrix _
    have hdet := hsub.det_nonneg
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
] at hdet
    have hji : rho j i = star (rho i j) := (h.isHermitian.apply j i).symm
    have hii : star (rho i i) = rho i i := h.isHermitian.apply i i
    have hjj : star (rho j j) = rho j j := h.isHermitian.apply j j
    have hiim : (rho i i).im = 0 := Complex.conj_eq_iff_im.mp hii
    have hjjim : (rho j j).im = 0 := Complex.conj_eq_iff_im.mp hjj
    have hle : rho i j * rho j i ≤ rho i i * rho j j := sub_nonneg.mp hdet
    have h1 : (rho i j * rho j i).re = ‖rho i j‖ ^ 2 := by
      rw [hji]
      have hc : rho i j * starRingEnd ℂ (rho i j) = ((‖rho i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']
        push_cast
        ring
      rw [show star (rho i j) = starRingEnd ℂ (rho i j) from rfl, hc, Complex.ofReal_re]
    have h2 : (rho i i * rho j j).re = (rho i i).re * (rho j j).re := by
      simp [Complex.mul_re, hiim, hjjim]
    have := hle
    rw [Complex.le_def] at this
    rw [h1, h2] at this
    exact this.1
  calc ∑ i, ∑ j, ‖rho i j‖ ^ 2
      ≤ ∑ i, ∑ j, (rho i i).re * (rho j j).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = (∑ i, (rho i i).re) * (∑ j, (rho j j).re) := by
        rw [Finset.sum_mul_sum]
    _ = 1 := by
        have ht : (∑ i, (rho i i).re) = 1 := by
          have : rho.trace = ∑ i, rho i i := rfl
          rw [this] at htr
          have := congrArg Complex.re htr
          simpa using this
        rw [ht]; norm_num
