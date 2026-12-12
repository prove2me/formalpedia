-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.sumFin_split_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:35:10.623101+00:00
-- url     : https://prove2.me/submissions/06c10682-1969-4c0f-b55a-944ee3460217

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f : Nat → Int) (m : Nat) :
    sumFin f (2 * m) = sumFin f m + sumFin (fun k => f (k + m)) m := by
  have haux : ∀ r, sumFin f (m + r) = sumFin f m + sumFin (fun k => f (k + m)) r := by
    intro r
    induction r with
    | zero => simp [sumFin]
    | succ r ih =>
      have : m + (r + 1) = (m + r) + 1 := by omega
      rw [this, sumFin, ih, sumFin]
      have hcomm : r + m = m + r := by omega
      rw [hcomm]; omega
  have h2m : 2 * m = m + m := by omega
  rw [h2m, haux m]
