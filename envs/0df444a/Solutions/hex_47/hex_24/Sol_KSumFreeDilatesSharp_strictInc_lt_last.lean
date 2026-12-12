-- Prove2me | solution 1 for KSumFreeDilatesSharp.strictInc_lt_last
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:19:19.810176+00:00
-- url     : https://prove2.me/submissions/4ea66ac6-c9e2-461b-bd7f-dff35f2f6a35

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution : ∀ (p : Nat) (xs : List Nat),
    strictIncFrom p xs → xs ≠ [] → p < lastWith p xs
  | _, [], _, hne => False.elim (hne rfl)
  | p, x :: xs, ⟨hpx, htail⟩, _ => by
    cases xs with
    | nil => exact hpx
    | cons y ys =>
      have h1 : x < lastWith x (y :: ys) := solution x (y :: ys) htail (by intro h; cases h)
      exact Nat.lt_trans hpx h1
