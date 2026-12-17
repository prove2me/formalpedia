-- Prove2me | solution 1 for beal_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T12:21:22.764485+00:00
-- url     : https://prove2.me/submissions/0cd15e73-5f17-457b-8aa8-8dd1bdbddbd6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2b.hex_c4.Thm_Beal_Conjecture__2bc4a6

theorem solution (a b c x y z : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (heq : a ^ x + b ^ y = c ^ z) :
    1 < Nat.gcd (Nat.gcd a b) c := by
  have h := Beal_Conjecture ha.ne' hb.ne' hc.ne' hx hy hz heq
  have hd : Finset.gcd ({a, b, c} : Finset ℕ) id ∣ Nat.gcd (Nat.gcd a b) c :=
    Nat.dvd_gcd (Nat.dvd_gcd (Finset.gcd_dvd (by simp)) (Finset.gcd_dvd (by simp)))
      (Finset.gcd_dvd (by simp))
  have hn : 0 < Nat.gcd (Nat.gcd a b) c := Nat.gcd_pos_of_pos_right _ hc
  exact h.trans_le (Nat.le_of_dvd hn hd)
