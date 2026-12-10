-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cov_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T09:41:08.198735+00:00
-- url     : https://prove2.me/submissions/ecc24bf2-064f-4a61-967b-b17f20444cd2

import Mathlib
theorem solution (s : ℕ) : ∑ i : Fin (2 * s + 1), (if decide ((i : ℕ) % 2 = 0) = true then 0 else 1) ≤ s := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) + 1 = (2*n+1) + 1 + 1 by ring, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [Fin.val_last]
    have : (2*n+1) % 2 = 1 := by omega
    have h2 : (2*n+1+1) % 2 = 0 := by omega
    simp only [Fin.coe_castSucc, Fin.val_last, this, h2] at *
    simp at *
    omega
