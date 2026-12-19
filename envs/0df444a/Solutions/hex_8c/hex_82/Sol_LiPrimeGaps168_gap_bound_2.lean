-- Prove2me | solution 2 for LiPrimeGaps168.gap_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:00:46.474323+00:00
-- url     : https://prove2.me/submissions/40cf9b9f-1c82-4e7b-843d-9a16bbad750f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_b3.hex_ed.Thm_BoundedPrimeGap_bounded_prime_gap_158
open Filter

theorem solution :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) -
      (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := by
  apply liminf_le_of_frequently_le'
  rw [frequently_atTop]
  intro N
  obtain ⟨p, ⟨hp, q, hq, hpq, hbound⟩, hN⟩ :=
    BoundedPrimeGap.bounded_prime_gap_158.exists_gt (Nat.nth Nat.Prime N)
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have next : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ q :=
    (inc.monotone (Nat.count_strict_mono hp hpq)).trans_eq (Nat.nth_count hq)
  refine ⟨Nat.count Nat.Prime p, inc.le_iff_le.mp ?_, ?_⟩
  · rw [Nat.nth_count hp]
    exact hN.le
  · rw [Nat.nth_count hp]
    apply EReal.sub_le_of_le_add'
    have hgap : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ p + 168 := by omega
    exact_mod_cast hgap
