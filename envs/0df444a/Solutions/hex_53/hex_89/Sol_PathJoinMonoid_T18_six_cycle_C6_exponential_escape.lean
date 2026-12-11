-- Prove2me | solution 1 for PathJoinMonoid.T18_six_cycle_C6_exponential_escape
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:32:50.854028+00:00
-- url     : https://prove2.me/submissions/307d16f3-9de0-4065-9c67-bf1fd9bbc32e

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨-4, 0, 0, -1⟩ k = ⟨neg4pow k, 0, 0, neg1pow k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mul (mpow ⟨-4, 0, 0, -1⟩ k) ⟨-4, 0, 0, -1⟩ = _
    rw [ih]
    simp only [mul, neg4pow, neg1pow, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
