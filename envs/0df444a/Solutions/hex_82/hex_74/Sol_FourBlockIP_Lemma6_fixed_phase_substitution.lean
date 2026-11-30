-- Prove2me | solution 1 for FourBlockIP.Lemma6.fixed_phase_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:34:11.786954+00:00
-- url     : https://prove2.me/submissions/2affbb40-df17-4b8c-b507-16cd5f7c7c7d

import Mathlib

theorem solution {m n p ℓ : ℕ} (C : Matrix (Fin m) (Fin p) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (V : Matrix (Fin ℓ) (Fin p) ℝ) (b : Fin m → ℤ) (w : Fin ℓ → ℝ) (M : ℤ)
    (rhat v : Fin p → ℤ) (x : Fin n → ℤ) (s : Fin m → ℤ) :
    (C.mulVec (rhat + M • v) + A.mulVec x + s = b ↔
        A.mulVec x + s = (b - C.mulVec rhat) + M • (-(C.mulVec v))) ∧
    ((∀ i, ∑ j, V i j * (((rhat + M • v) j : ℤ) : ℝ) ≤ w i) ↔
        (∀ i, (M : ℝ) * ∑ j, V i j * ((v j : ℤ) : ℝ) ≤ w i - ∑ j, V i j * ((rhat j : ℤ) : ℝ))) := by
  constructor
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [smul_neg]
    constructor
    · intro h; rw [← h]; abel
    · intro h
      rw [add_assoc, h]; abel
  · have key : ∀ i, ∑ j, V i j * (((rhat + M • v) j : ℤ) : ℝ) =
        ∑ j, V i j * ((rhat j : ℤ) : ℝ) + (M : ℝ) * ∑ j, V i j * ((v j : ℤ) : ℝ) := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
      ring
    constructor
    · intro h i; have := h i; rw [key] at this; linarith
    · intro h i; rw [key]; have := h i; linarith
