-- Prove2me | solution 1 for YM227.sub_le_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:23:00.878216+00:00
-- url     : https://prove2.me/submissions/a4f6434d-ed2f-4649-bf6a-8207ce522fdf

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_0f.hex_ae.Thm_YM227_le_refl_z
import Theorems.hex_9a.hex_19.Thm_YM227_le_trans_z
import Theorems.hex_ab.hex_03.Thm_YM227_pred_le_z

open YM227

theorem solution (a : Nat) : ∀ b : Nat, a - b <= a
  | 0 => le_refl_z a
  | b + 1 => le_trans_z (pred_le_z (a - b)) (solution a b)
