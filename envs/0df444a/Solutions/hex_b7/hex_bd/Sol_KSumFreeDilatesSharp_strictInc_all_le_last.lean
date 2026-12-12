-- Prove2me | solution 1 for KSumFreeDilatesSharp.strictInc_all_le_last
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:20:05.215984+00:00
-- url     : https://prove2.me/submissions/6408d6df-5ecf-40b6-955b-82b538239c1e

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
import Theorems.hex_47.hex_24.Thm_KSumFreeDilatesSharp_strictInc_lt_last

open KSumFreeDilatesSharp

theorem solution : ∀ (p : Nat) (xs : List Nat),
    strictIncFrom p xs → ∀ z, z ∈ xs → z ≤ lastWith p xs
  | _, [], _, _, h => by cases h
  | p, x :: xs, ⟨_, htail⟩, z, hz => by
    cases hz with
    | head =>
      cases xs with
      | nil => exact Nat.le_refl x
      | cons y ys =>
        have hlt := strictInc_lt_last x (y :: ys) htail (by intro h; cases h)
        exact Nat.le_of_lt hlt
    | tail _ hmem =>
      exact solution x xs htail z hmem
