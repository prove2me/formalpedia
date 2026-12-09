-- Prove2me | solution 1 for SignedHermitianBN.chromatic_sum_sq_dev_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:35:41.316738+00:00
-- url     : https://prove2.me/submissions/4fd04f80-7990-495c-b5a0-6b4f4e575caa

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98
import Theorems.hex_1d.hex_20.Thm_SignedHermitianBN_sq_nonneg_int

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (r S : Int) (xs : List Int) :
    0 ≤ sumSqDev r S xs := by
  induction xs with
  | nil => dsimp [sumSqDev]; omega
  | cons x rest ih =>
    dsimp [sumSqDev]
    have h := sq_nonneg_int (r * x - S)
    omega
