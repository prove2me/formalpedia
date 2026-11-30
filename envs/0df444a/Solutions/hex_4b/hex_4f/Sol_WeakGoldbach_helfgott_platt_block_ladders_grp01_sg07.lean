-- Prove2me | solution 1 for WeakGoldbach.helfgott_platt_block_ladders_grp01_sg07
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T16:26:38.20567+00:00
-- url     : https://prove2.me/submissions/839b4b13-1be6-4485-9699-0dd95808f0c4

import Mathlib.Data.Nat.Prime.Basic
import Theorems.hex_2f.hex_45.Thm_WeakGoldbach_helfgott_platt_block_ladders

theorem solution (b : ℕ) (hb_lo : 29562 ≤ b) (hb_hi : b < 34489) :
    ∃ (k : ℕ) (p : ℕ → ℕ),
      (∀ i, i ≤ k → Nat.Prime (p i)) ∧
      (b*18014398509481984000000000 < p 0 ∧
        p 0 ≤ b*18014398509481984000000000 + 2*10^18) ∧
      (∀ i, i < k → p i < p (i+1) ∧ p (i+1) < p i + 4*10^18) ∧
      (p k ≤ (b+1)*18014398509481984000000000 ∧
        (b+1)*18014398509481984000000000 < p k + 2*10^18) :=
  WeakGoldbach.helfgott_platt_block_ladders b (by omega)
