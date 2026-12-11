-- Prove2me | solution 1 for WignerMomentMagic.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:50:12.947488+00:00
-- url     : https://prove2.me/submissions/ebb231ef-0d8e-407f-aee5-eec68d57eedf

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))
