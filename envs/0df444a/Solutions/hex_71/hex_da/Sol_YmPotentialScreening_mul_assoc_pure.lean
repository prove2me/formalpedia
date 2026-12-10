-- Prove2me | solution 1 for YmPotentialScreening.mul_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:31:26.456119+00:00
-- url     : https://prove2.me/submissions/0735125d-b284-4409-97c8-561024f730e6

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_f5.hex_7e.Thm_YmPotentialScreening_mul_add_pure

open YmPotentialScreening

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, mul_add_pure]
