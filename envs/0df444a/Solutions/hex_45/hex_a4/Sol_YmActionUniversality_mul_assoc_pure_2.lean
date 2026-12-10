-- Prove2me | solution 2 for YmActionUniversality.mul_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:50:25.131458+00:00
-- url     : https://prove2.me/submissions/2d15a2a3-e436-4f59-96ab-2d0d35e7447e

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_78.hex_07.Thm_YmActionUniversality_mul_add_pure

open YmActionUniversality

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, mul_add_pure]
