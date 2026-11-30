-- Prove2me | solution 1 for WeakGoldbach.helfgott_platt_block_ladders_grp06
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T16:10:28.009206+00:00
-- url     : https://prove2.me/submissions/03bb4bcf-3cee-4c1f-81d9-9905bc4d242b

import Mathlib.Data.Nat.Prime.Basic
import Theorems.hex_2f.hex_45.Thm_WeakGoldbach_helfgott_platt_block_ladders

theorem solution (b : ℕ) (hb_lo : 246350 ≤ b) (hb_hi : b < 295620) :
    ∃ (k : ℕ) (p : ℕ → ℕ),
      (∀ i, i ≤ k → Nat.Prime (p i)) ∧
      (b*18014398509481984000000000 < p 0 ∧
        p 0 ≤ b*18014398509481984000000000 + 2*10^18) ∧
      (∀ i, i < k → p i < p (i+1) ∧ p (i+1) < p i + 4*10^18) ∧
      (p k ≤ (b+1)*18014398509481984000000000 ∧
        (b+1)*18014398509481984000000000 < p k + 2*10^18) :=
  WeakGoldbach.helfgott_platt_block_ladders b (by omega)
