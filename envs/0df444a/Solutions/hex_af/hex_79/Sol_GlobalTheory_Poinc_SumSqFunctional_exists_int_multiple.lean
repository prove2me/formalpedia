-- Prove2me | solution 1 for GlobalTheory.Poinc.SumSqFunctional.exists_int_multiple
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:37:34.367355+00:00
-- url     : https://prove2.me/submissions/dcef03a6-114d-47b5-b46a-0c1f6cf83084

import Mathlib
theorem solution {r : ℕ} (q : Fin r → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ w : Fin r → ℤ, ∀ i, (w i : ℚ) = d * q i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos), fun i => (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), fun i => ?_⟩
  have h1 : (∏ j, (q j).den : ℕ) = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [h1]
  push_cast
  have h2 : ((q i).den : ℚ) * q i = (q i).num := by
    have := Rat.mul_den_eq_num (q i)
    rw [mul_comm] at this; exact this
  calc ((q i).num : ℚ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ)
      = (((q i).den : ℚ) * q i) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := by rw [h2]
    _ = _ := by ring
