-- Prove2me | solution 1 for QIPBridge.hs_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T23:46:24.602823+00:00
-- url     : https://prove2.me/submissions/daaab2c0-2fbd-473e-8a1d-9407392067d0

import Mathlib

open scoped BigOperators

/-- Cauchy--Schwarz for the Hilbert--Schmidt inner product. -/
theorem solution {d : Type*} [Fintype d] (rho A : Matrix d d ℂ) :
    ‖(rho * A).trace‖ ≤ Real.sqrt (∑ i, ∑ j, ‖rho i j‖ ^ 2) *
      Real.sqrt (∑ i, ∑ j, ‖A j i‖ ^ 2) := by
  have hCS : ∀ f g : d × d → ℝ, (∀ p, 0 ≤ f p) → (∀ p, 0 ≤ g p) →
      (∑ p, f p * g p) ≤ Real.sqrt (∑ p, f p ^ 2) * Real.sqrt (∑ p, g p ^ 2) := by
    intro f g hf hg
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (d × d)) f g
    have hsumnn : 0 ≤ ∑ p, f p * g p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hf p) (hg p)
    have h1 : (0:ℝ) ≤ ∑ p, f p ^ 2 := Finset.sum_nonneg fun p _ => by positivity
    have h2 : (0:ℝ) ≤ ∑ p, g p ^ 2 := Finset.sum_nonneg fun p _ => by positivity
    calc ∑ p, f p * g p
        ≤ Real.sqrt ((∑ p, f p ^ 2) * ∑ p, g p ^ 2) := by
          rw [← Real.sqrt_sq hsumnn]
          exact Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ p, f p ^ 2) * Real.sqrt (∑ p, g p ^ 2) := Real.sqrt_mul h1 _
  have htrace : (rho * A).trace = ∑ i, ∑ j, rho i j * A j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [htrace]
  have hstep : ‖∑ i, ∑ j, rho i j * A j i‖ ≤ ∑ i, ∑ j, ‖rho i j‖ * ‖A j i‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun j _ => le_of_eq (norm_mul _ _)
  have hprod : (∑ i, ∑ j, ‖rho i j‖ * ‖A j i‖)
      = ∑ p : d × d, ‖rho p.1 p.2‖ * ‖A p.2 p.1‖ := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    try simp
  rw [hprod] at hstep
  refine hstep.trans ?_
  have h := hCS (fun p : d × d => ‖rho p.1 p.2‖) (fun p : d × d => ‖A p.2 p.1‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine h.trans (le_of_eq ?_)
  congr 1
  · rw [← Finset.univ_product_univ, Finset.sum_product]; try simp
  · rw [← Finset.univ_product_univ, Finset.sum_product]; try simp
