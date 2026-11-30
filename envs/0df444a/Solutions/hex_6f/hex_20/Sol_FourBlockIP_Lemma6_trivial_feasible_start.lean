-- Prove2me | solution 1 for FourBlockIP.Lemma6.trivial_feasible_start
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:23:12.822064+00:00
-- url     : https://prove2.me/submissions/9fb6b16d-ba77-4ab7-952b-058ac4026636

import Mathlib

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (l u : Fin n → ℤ) (hlu : ∀ j, l j ≤ u j)
    (bhat : Fin m → ℤ) (U : ℤ) (hU : ∀ i, ∑ j, |A i j| ≤ U) :
    let x : Fin n → ℤ := l
    let s : Fin m → ℤ := bhat - A.mulVec l
    let D : ℤ := ((Finset.univ.sup fun j => (u j - l j).natAbs : ℕ) : ℤ)
    A.mulVec x + s = bhat ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ i, bhat i - A.mulVec l i - U * D ≤ s i ∧ s i ≤ bhat i - A.mulVec l i + U * D) := by
  intro x s D
  refine ⟨by simp [x, s], fun j => ⟨le_refl _, hlu j⟩, fun i => ?_⟩
  have hU0 : 0 ≤ U := le_trans (Finset.sum_nonneg (fun j _ => abs_nonneg (A i j))) (hU i)
  have hD : 0 ≤ D := by positivity
  have : 0 ≤ U * D := mul_nonneg hU0 hD
  simp only [s, Pi.sub_apply]
  constructor <;> linarith
