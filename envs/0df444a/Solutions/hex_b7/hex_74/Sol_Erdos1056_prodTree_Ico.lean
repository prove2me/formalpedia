-- Prove2me | solution 1 for Erdos1056.prodTree_Ico
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:11:26.820852+00:00
-- url     : https://prove2.me/submissions/71c709b0-1e96-44fe-aff5-386e6e9e2b9b

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Mathlib.Tactic.Ring

open Finset

namespace Erdos1056

theorem slowProd_eq (p a : ℕ) : ∀ n, slowProd p a n = (∏ x ∈ Ico a (a + n), x) % p
  | 0 => by simp [slowProd]
  | n + 1 => by
    rw [slowProd, slowProd_eq p a n, ← Nat.add_assoc, prod_Ico_succ_top (by omega), Nat.mod_mul_mod]

theorem block_eq (a : ℕ) : ∏ x ∈ Ico a (a + 64), x = a * (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) * (a + 8) * (a + 9) * (a + 10) * (a + 11) * (a + 12) * (a + 13) * (a + 14) * (a + 15) * (a + 16) * (a + 17) * (a + 18) * (a + 19) * (a + 20) * (a + 21) * (a + 22) * (a + 23) * (a + 24) * (a + 25) * (a + 26) * (a + 27) * (a + 28) * (a + 29) * (a + 30) * (a + 31) * (a + 32) * (a + 33) * (a + 34) * (a + 35) * (a + 36) * (a + 37) * (a + 38) * (a + 39) * (a + 40) * (a + 41) * (a + 42) * (a + 43) * (a + 44) * (a + 45) * (a + 46) * (a + 47) * (a + 48) * (a + 49) * (a + 50) * (a + 51) * (a + 52) * (a + 53) * (a + 54) * (a + 55) * (a + 56) * (a + 57) * (a + 58) * (a + 59) * (a + 60) * (a + 61) * (a + 62) * (a + 63) := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  simp only [prod_range_succ, prod_range_zero]
  ring

theorem prodTree_eq (p : ℕ) : ∀ (d a n : ℕ), n ≤ 64 * 2 ^ d →
    prodTree p d a n = (∏ x ∈ Ico a (a + n), x) % p := by
  intro d
  induction d with
  | zero =>
    intro a n _
    unfold prodTree
    split_ifs with h
    · subst h; rw [block_eq]
    · exact slowProd_eq p a n
  | succ d ih =>
    intro a n hn
    unfold prodTree
    split_ifs with h
    · exact ih a n h
    · have hn' : n - 64 * 2 ^ d ≤ 64 * 2 ^ d := by rw [pow_succ] at hn; omega
      have hs : a + 64 * 2 ^ d + (n - 64 * 2 ^ d) = a + n := by omega
      rw [ih a _ le_rfl, ih _ _ hn', ← Nat.mul_mod, hs,
        prod_Ico_consecutive _ (by omega : a ≤ a + 64 * 2 ^ d) (by omega : a + 64 * 2 ^ d ≤ a + n)]

end Erdos1056

theorem solution (p d : ℕ) {a b : ℕ} (hab : a ≤ b) (hd : b - a ≤ 64 * 2 ^ d) :
    (∏ x ∈ Ico a b, x) % p = Erdos1056.prodTree p d a (b - a) := by
  rw [Erdos1056.prodTree_eq p d a (b - a) hd, Nat.add_sub_cancel' hab]
