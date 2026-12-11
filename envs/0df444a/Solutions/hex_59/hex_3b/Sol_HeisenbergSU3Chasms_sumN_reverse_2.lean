-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_reverse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:03:50.589003+00:00
-- url     : https://prove2.me/submissions/44233946-7ee0-49d5-a76b-4d27d8f223e6

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_dd.hex_fa.Thm_HeisenbergSU3Chasms_sumN_congr
import Theorems.hex_a6.hex_34.Thm_HeisenbergSU3Chasms_sumN_succ_front

open HeisenbergSU3Chasms

theorem solution (m : Nat) (f : Nat → Rat) :
    sumN m (fun i => f (m - 1 - i)) = sumN m f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hsimp : (fun i => f (k + 1 - 1 - i)) = (fun i => f (k - i)) := rfl
    rw [hsimp, sumN_succ_front k (fun i => f (k - i))]
    have h0 : k - 0 = k := Nat.sub_zero k
    rw [h0]
    have htail : sumN k (fun i => f (k - (i + 1))) = sumN k (fun i => f (k - 1 - i)) :=
      sumN_congr k _ _ (fun i _ => by congr 1; omega)
    rw [htail, ih]
    simp only [sumN]
    grind
