-- Prove2me | solution 1 for AbelianRamsey.shift_bijection_const
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:21:11.894714+00:00
-- url     : https://prove2.me/submissions/232f7c72-bbd1-41a8-8d31-d20c447f4dca

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r : Nat) (hr : 2 ≤ r) (eps : Nat → Bool)
    (hinj : ∀ x y, x < r → y < r →
      (x + if eps x then 1 else 0) % r = (y + if eps y then 1 else 0) % r → x = y) :
    ∀ x y, x < r → y < r → eps x = eps y := by
  have forward : ∀ a b, a ≤ b → b < r → eps a = true → eps b = true := by
    intro a b
    induction b with
    | zero =>
      intro ha _ he
      rw [show a = 0 by omega] at he
      exact he
    | succ b ih =>
      intro ha hb he
      by_cases hab : a = b + 1
      · rw [hab] at he
        exact he
      have ht := ih (by omega) (by omega) he
      by_cases hnext : eps (b + 1) = true
      · exact hnext
      have bad := hinj b (b + 1) (by omega) hb (by simp [ht, hnext])
      omega
  have back (a : Nat) (ha : a < r) (he : eps a = true) : eps 0 = true := by
    have ht := forward a (r - 1) (by omega) (by omega) he
    by_cases h0 : eps 0 = true
    · exact h0
    have bad := hinj (r - 1) 0 (by omega) (by omega) (by
      simp [ht, h0, show r - 1 + 1 = r by omega])
    omega
  intro x y hx hy
  by_cases h0 : eps 0 = true
  · exact (forward 0 x (Nat.zero_le _) hx h0).trans (forward 0 y (Nat.zero_le _) hy h0).symm
  · have hnx : eps x ≠ true := fun h => h0 (back x hx h)
    have hny : eps y ≠ true := fun h => h0 (back y hy h)
    exact (Bool.eq_false_iff.mpr hnx).trans (Bool.eq_false_iff.mpr hny).symm
