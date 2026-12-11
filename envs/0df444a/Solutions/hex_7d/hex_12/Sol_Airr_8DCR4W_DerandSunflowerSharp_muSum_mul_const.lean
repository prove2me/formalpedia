-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.muSum_mul_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:03:28.065219+00:00
-- url     : https://prove2.me/submissions/65018955-922a-426b-b2e4-a770a5610627

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b c : Int) :
    ∀ (m : Nat) (f : List Bool → Int),
      muSum a b m (fun xs => c * f xs) = c * muSum a b m f
  | 0, _ => rfl
  | m + 1, f => by
    unfold muSum
    rw [solution a b c m (fun xs => f (false :: xs)),
        solution a b c m (fun xs => f (true :: xs)),
        Int.mul_add, Int.mul_left_comm b c, Int.mul_left_comm a c]
