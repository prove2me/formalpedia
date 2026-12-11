-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.muSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:03:16.761872+00:00
-- url     : https://prove2.me/submissions/5cf3e42f-5daa-4c14-a1d6-482661338669

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) :
    ∀ (m : Nat) (f g : List Bool → Int),
      muSum a b m (fun xs => f xs + g xs) = muSum a b m f + muSum a b m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    unfold muSum
    rw [solution a b m (fun xs => f (false :: xs)) (fun xs => g (false :: xs)),
        solution a b m (fun xs => f (true :: xs)) (fun xs => g (true :: xs)),
        Int.mul_add, Int.mul_add]
    omega
