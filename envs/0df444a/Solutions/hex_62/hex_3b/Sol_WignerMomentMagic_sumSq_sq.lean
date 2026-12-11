-- Prove2me | solution 1 for WignerMomentMagic.sumSq_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:55:54.305829+00:00
-- url     : https://prove2.me/submissions/cbb43a19-3bcd-4317-9144-3526f395e98c

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) : sumSq (xs.map (fun x => x * x)) = sumPow 4 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumSq, sumPow, ipowInt, Int.mul_one]
    rw [ih, Int.mul_assoc x x (x * x)]
