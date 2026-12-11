-- Prove2me | solution 1 for WignerMomentMagic.sumAbs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:56:11.369844+00:00
-- url     : https://prove2.me/submissions/512a1e78-caee-4ab1-9458-2dbe3a344bbb

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) : 0 ≤ sumAbs xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [sumAbs]
    cases Int.decLt x 0 with
    | isTrue h => simp only [h, ↓reduceIte]; omega
    | isFalse h => simp only [h, ↓reduceIte]; omega
