-- Prove2me | solution 1 for Conway99Terwilliger.triangle_t555_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:21:14.402227+00:00
-- url     : https://prove2.me/submissions/26ab6ad7-5521-474b-b969-2cf86384e34e

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution
    (T255 T444 T445 T455 T555 E1 E2 E4 : Nat)
    (h_tot : T255 + T444 + T445 + T455 + T555 = 140)
    (h_255 : T255 = E2)
    (h_e4  : 3 * T444 + 2 * T445 + T455 = E4)
    (h_sum : E4 + E1 + 2 * E2 = 84) :
    T555 = 56 + E1 + T255 + 2 * T444 + T445 ∧ T555 ≥ 56 + E1 + E2 := by
  have h1 :
      (T255 + T444 + T445 + T455) + T555 =
      (T255 + T444 + T445 + T455) + (56 + E1 + T255 + 2 * T444 + T445) := by
    have hmul3 : 3 * T444 = T444 + 2 * T444 := by rw [Nat.succ_mul]; rw [Nat.add_comm]
    have hmul2 : 2 * T445 = T445 + T445 := by rw [Nat.succ_mul, Nat.one_mul]
    have hmule2 : 2 * E2 = E2 + E2 := by rw [Nat.succ_mul, Nat.one_mul]
    calc
      (T255 + T444 + T445 + T455) + T555
          = 140 := h_tot
      _ = 84 + 56 := rfl
      _ = (E4 + E1 + 2 * E2) + 56 := by rw [h_sum]
      _ = ((3 * T444 + 2 * T445 + T455) + E1 + (E2 + E2)) + 56 := by rw [h_e4, hmule2]
      _ = (((T444 + 2 * T444) + (T445 + T445) + T455) + E1 + (T255 + T255)) + 56 := by
            rw [← hmul3, ← hmul2, ← h_255]
      _ = (T255 + T444 + T445 + T455) + (56 + E1 + T255 + 2 * T444 + T445) := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have heq : T555 = 56 + E1 + T255 + 2 * T444 + T445 := Nat.add_left_cancel h1
  have hge : T555 ≥ 56 + E1 + E2 := by
    rw [heq, h_255, Nat.add_assoc]
    exact Nat.le_add_right _ _
  exact ⟨heq, hge⟩
