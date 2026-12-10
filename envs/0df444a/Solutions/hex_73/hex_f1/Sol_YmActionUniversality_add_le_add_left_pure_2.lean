-- Prove2me | solution 2 for YmActionUniversality.add_le_add_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:49:56.984697+00:00
-- url     : https://prove2.me/submissions/c918bd15-d8da-4b8f-a1df-6294d9270be9

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by
  induction h with
  | refl => exact Nat.le_refl (k + a)
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_succ (k + m))
