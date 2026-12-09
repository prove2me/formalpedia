-- Prove2me | solution 1 for CoronaSNFCore.bezout_coprime_row_elim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:06:56.680545+00:00
-- url     : https://prove2.me/submissions/08169d7a-273c-4adb-9c49-ff132d0eaf18

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (k c x y b : Int) (hbez : k * x + c * y = 1) :
    (1 - k * x) * b = c * (y * b) := by
  have h1 : 1 - k * x = c * y := by omega
  rw [h1, Int.mul_assoc]
