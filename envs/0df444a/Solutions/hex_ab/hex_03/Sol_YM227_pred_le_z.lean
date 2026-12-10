-- Prove2me | solution 1 for YM227.pred_le_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:22:49.447951+00:00
-- url     : https://prove2.me/submissions/b59ccbc7-7463-4e47-a568-03dad9038322

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_0f.hex_ae.Thm_YM227_le_refl_z

open YM227

theorem solution : ∀ a : Nat, a - 1 <= a
  | 0 => le_refl_z 0
  | n + 1 => Nat.le_succ_of_le (le_refl_z n)
