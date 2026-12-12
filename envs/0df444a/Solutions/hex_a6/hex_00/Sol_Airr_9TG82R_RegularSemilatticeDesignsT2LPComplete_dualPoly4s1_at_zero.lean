-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.dualPoly4s1_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:22:27.651916+00:00
-- url     : https://prove2.me/submissions/815b716a-b53f-40c3-8b97-fd9d0ca4bbbd

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (s : Nat) :
    dualPoly4s1 s 0 = 4 * (s : Int) * (4 * (s : Int) + 4) := by
  unfold dualPoly4s1 altSign
  simp only [Nat.zero_mod, ↓reduceIte]
  have h0 : ((4 * s + 1 : Nat) : Int) - 2 * ((0 : Nat) : Int) = 4 * (s : Int) + 1 := by omega
  rw [h0]
  have c : 4 * (s : Int) * (4 * (s : Int)) = (4 * 4) * ((s : Int) * (s : Int)) := by ac_rfl
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, c]
  omega
