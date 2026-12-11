-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.muSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:04:12.125151+00:00
-- url     : https://prove2.me/submissions/18856bf8-acfd-4520-b848-dae53b825464

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) :
    ∀ (m : Nat) (f g : List Bool → Int),
      (∀ xs : List Bool, f xs = g xs) → muSum a b m f = muSum a b m g
  | 0, f, g, h => h []
  | m + 1, f, g, h => by
    unfold muSum
    rw [solution a b m (fun xs => f (false :: xs)) (fun xs => g (false :: xs)) (fun xs => h (false :: xs)),
        solution a b m (fun xs => f (true :: xs)) (fun xs => g (true :: xs)) (fun xs => h (true :: xs))]
