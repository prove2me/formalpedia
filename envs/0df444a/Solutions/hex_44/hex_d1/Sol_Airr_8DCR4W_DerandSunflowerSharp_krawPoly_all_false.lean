-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.krawPoly_all_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:05:18.864805+00:00
-- url     : https://prove2.me/submissions/4db3b1aa-faaa-44f5-aaeb-9be048dbd775

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_c0.hex_fc.Thm_Airr_8DCR4W_DerandSunflowerSharp_eKraw_all_false

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b m : Nat) :
    ∀ k : Nat, krawPoly (a : Int) (b : Int) k (List.replicate m false) = (biasedSum a b m k : Int) := by
  intro k
  induction k with
  | zero =>
    unfold krawPoly biasedSum
    rw [eKraw_all_false, Int.pow_zero, Int.mul_one]
  | succ j ih =>
    unfold krawPoly biasedSum
    rw [ih, eKraw_all_false]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
