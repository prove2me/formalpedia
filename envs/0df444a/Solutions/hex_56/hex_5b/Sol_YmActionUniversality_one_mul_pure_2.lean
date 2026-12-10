-- Prove2me | solution 2 for YmActionUniversality.one_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:50:47.180844+00:00
-- url     : https://prove2.me/submissions/db8b7e09-ca4f-40ce-8c23-4b79430292f2

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_43.hex_f3.Thm_YmActionUniversality_succ_mul_pure
import Theorems.hex_fd.hex_f7.Thm_YmActionUniversality_zero_add_pure
import Theorems.hex_61.hex_08.Thm_YmActionUniversality_zero_mul_pure

open YmActionUniversality

theorem solution (a : Nat) : 1 * a = a := by
  rw [succ_mul_pure 0 a, zero_mul_pure, zero_add_pure]
