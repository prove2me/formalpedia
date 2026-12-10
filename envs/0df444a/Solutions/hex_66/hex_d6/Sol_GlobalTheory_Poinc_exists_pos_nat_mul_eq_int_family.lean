-- Prove2me | solution 1 for GlobalTheory.Poinc.exists_pos_nat_mul_eq_int_family
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:44:35.263577+00:00
-- url     : https://prove2.me/submissions/51eee398-9dba-4861-b583-3e39c5f4213a

import Mathlib

open Classical in
theorem solution {κ : Type} [Fintype κ] (f : κ → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : κ → ℤ, ∀ k, (z k : ℚ) = D * f k := by
  refine ⟨∏ k, (f k).den, Finset.prod_pos (fun k _ => (f k).den_pos), fun k => (f k).num * ∏ j ∈ Finset.univ.erase k, ((f j).den : ℤ), fun k => ?_⟩
  push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ((f k).den : ℚ)) (Finset.mem_univ k)]
  have : (f k) * (f k).den = (f k).num := Rat.mul_den_eq_num (f k)
  calc ((f k).num : ℚ) * ∏ j ∈ Finset.univ.erase k, ((f j).den : ℚ)
      = ((f k) * (f k).den) * ∏ j ∈ Finset.univ.erase k, ((f j).den : ℚ) := by rw [this]
    _ = _ := by ring
