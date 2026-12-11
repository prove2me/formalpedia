-- Prove2me | solution 1 for WignerMomentMagic.sumPow1_iabs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:54:57.968316+00:00
-- url     : https://prove2.me/submissions/4275fed3-47c5-4f04-9478-883d9fd71030

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) : sumPow 1 (xs.map iabs) = sumAbs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumPow, sumAbs, ipowInt, Int.mul_one, iabs]; rw [ih]
