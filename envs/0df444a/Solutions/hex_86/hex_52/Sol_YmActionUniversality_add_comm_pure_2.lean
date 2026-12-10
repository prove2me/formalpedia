-- Prove2me | solution 2 for YmActionUniversality.add_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:47:45.705011+00:00
-- url     : https://prove2.me/submissions/6e0b139b-8056-4ef6-9ca3-131fd210c632

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_0a.hex_5a.Thm_YmActionUniversality_succ_add_pure
import Theorems.hex_fd.hex_f7.Thm_YmActionUniversality_zero_add_pure

open YmActionUniversality

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero =>
    rw [zero_add_pure]
    rfl
  | succ k ih =>
    rw [succ_add_pure]
    exact congrArg Nat.succ ih
