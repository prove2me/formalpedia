-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.factNat_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:17:09.386507+00:00
-- url     : https://prove2.me/submissions/f2847898-6faf-4846-b1ec-24253652bc01

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution : ∀ r : Nat, 0 < (factNat r : Int)
  | 0 => by decide
  | r + 1 => by
    have ih := solution r
    simp only [factNat]
    have hc : (((r + 1) * factNat r : Nat) : Int) = ((r + 1 : Nat) : Int) * (factNat r : Int) :=
      Int.natCast_mul _ _
    rw [hc]
    exact Int.mul_pos (by omega) ih
