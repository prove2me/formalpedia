-- Prove2me | solution 2 for YmActionUniversality.add_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:48:02.748477+00:00
-- url     : https://prove2.me/submissions/45df2b7b-7fe0-414d-bd91-faffb3c98e8d

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
