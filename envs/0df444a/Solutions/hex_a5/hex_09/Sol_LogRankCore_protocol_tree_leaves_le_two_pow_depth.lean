-- Prove2me | solution 1 for LogRankCore.protocol_tree_leaves_le_two_pow_depth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:10:57.165294+00:00
-- url     : https://prove2.me/submissions/bee2f266-028a-4e95-b798-4f5989c267e3

import Definitions.hex_ed.hex_ff.Def_LogRankCore_95WSCZ
import Theorems.hex_19.hex_27.Thm_LogRankCore_two_pow_mono

open LogRankCore

theorem solution {L : Type} (T : ProtoTree L) :
    leafCount T ≤ 2 ^ (treeDepth T) := by
  induction T with
  | leaf _ =>
    unfold leafCount treeDepth
    decide
  | node l r ihl ihr =>
    unfold leafCount treeDepth
    have hl : 2 ^ treeDepth l ≤ 2 ^ max (treeDepth l) (treeDepth r) :=
      two_pow_mono (Nat.le_max_left _ _)
    have hr : 2 ^ treeDepth r ≤ 2 ^ max (treeDepth l) (treeDepth r) :=
      two_pow_mono (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max (treeDepth l) (treeDepth r)) =
        2 ^ max (treeDepth l) (treeDepth r) * 2 := by
      rw [Nat.add_comm 1, Nat.pow_succ]
    rw [hpow]
    omega
