-- Prove2me | solution 1 for ChoresWMMS.dp_state_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:18:51.536493+00:00
-- url     : https://prove2.me/submissions/e0e7a440-6065-450a-9fd2-73ad53355abf

import Mathlib

open Finset

theorem solution (R m : ℕ) (c : Fin R → ℕ) (hc : ∑ r, c r ≤ m) :
    Fintype.card ((r : Fin R) → Fin (c r + 1)) = ∏ r, (c r + 1) ∧
    ∏ r, (c r + 1) ≤ (m + 1) ^ R := by
  refine ⟨by simp [Fintype.card_pi], ?_⟩
  have hle : ∀ r, c r + 1 ≤ m + 1 := by
    intro r
    have : c r ≤ ∑ r, c r := Finset.single_le_sum (fun r _ => Nat.zero_le _) (mem_univ r)
    omega
  calc ∏ r, (c r + 1) ≤ ∏ _r : Fin R, (m + 1) := Finset.prod_le_prod' fun r _ => hle r
    _ = (m + 1) ^ R := by simp
