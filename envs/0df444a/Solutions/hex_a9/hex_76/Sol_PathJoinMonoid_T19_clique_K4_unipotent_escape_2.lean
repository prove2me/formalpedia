-- Prove2me | solution 2 for PathJoinMonoid.T19_clique_K4_unipotent_escape
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:33:02.216467+00:00
-- url     : https://prove2.me/submissions/7a8a53e3-71b4-4589-beb0-f5500ab19c6a

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨-3, -2, 2, 1⟩ k =
      ⟨neg1pow k * (2 * (k : Int) + 1), neg1pow k * (2 * (k : Int)),
       neg1pow k * (-(2 * (k : Int))), neg1pow k * (1 - 2 * (k : Int))⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mul (mpow ⟨-3, -2, 2, 1⟩ k) ⟨-3, -2, 2, 1⟩ = _
    rw [ih]
    simp only [mul, neg1pow, Mat2.mk.injEq]
    -- Note neg1pow k is always 1 or -1; prove by helper
    have hs : neg1pow k = 1 ∨ neg1pow k = -1 := by
      clear ih
      induction k with
      | zero => left; rfl
      | succ j ihj =>
        rcases ihj with h | h
        · right; simp [neg1pow, h]
        · left; simp [neg1pow, h]
    rcases hs with h | h <;> simp only [h] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
