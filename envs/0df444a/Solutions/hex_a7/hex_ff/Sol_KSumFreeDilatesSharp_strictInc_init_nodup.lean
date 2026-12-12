-- Prove2me | solution 1 for KSumFreeDilatesSharp.strictInc_init_nodup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:22:14.493157+00:00
-- url     : https://prove2.me/submissions/dbe16259-e1cc-424b-b274-bb27edd625b8

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution : ∀ (p : Nat) (xs : List Nat),
    strictIncFrom p xs → listNodup (initWith p xs)
  | _, [], _ => trivial
  | p, x :: xs, ⟨hpx, htail⟩ => by
    refine ⟨?_, solution x xs htail⟩
    intro hmem
    -- every element of initWith x xs is >= x > p
    have hge : ∀ (q : Nat) (ys : List Nat), strictIncFrom q ys → ∀ z, z ∈ initWith q ys → q ≤ z := by
      intro q ys
      induction ys generalizing q with
      | nil => intro _ _ hz; cases hz
      | cons y ys ih =>
        intro ⟨hqy, hyt⟩ z hz
        cases hz with
        | head => exact Nat.le_refl q
        | tail _ htl => exact Nat.le_trans (Nat.le_of_lt hqy) (ih y hyt z htl)
    have hp_le := hge x xs htail p hmem
    omega
