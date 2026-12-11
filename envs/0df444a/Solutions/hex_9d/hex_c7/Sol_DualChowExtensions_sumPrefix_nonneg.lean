-- Prove2me | solution 1 for DualChowExtensions.sumPrefix_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:11:20.984902+00:00
-- url     : https://prove2.me/submissions/0ea836bd-7669-49f2-b38f-63600f7c5337

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (f : Nat → Int) (n : Nat)
    (hf : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sumPrefix f n := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    have h1 : 0 ≤ sumPrefix f m := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 : 0 ≤ f m := hf m (Nat.lt_succ_self m)
    change 0 ≤ sumPrefix f m + f m
    omega
