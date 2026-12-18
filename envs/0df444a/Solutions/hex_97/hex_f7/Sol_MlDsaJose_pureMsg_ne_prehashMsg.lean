-- Prove2me | solution 1 for MlDsaJose.pureMsg_ne_prehashMsg
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:55:59.608413+00:00
-- url     : https://prove2.me/submissions/e3e02ea5-8ad8-4b05-9d6e-f5ab5151f87c

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

open MlDsaJose

theorem solution (c₁ c₂ M oid ph x : List Byte) (h : pureMsg c₁ M = some x) :
    prehashMsg c₂ oid ph ≠ some x := by
  intro h'
  unfold pureMsg at h
  unfold prehashMsg at h'
  split_ifs at h h' with h1 h2
  simp only [Option.some.injEq] at h h'
  have := h.trans h'.symm
  simp only [List.cons.injEq] at this
  have h01 := this.1
  revert h01
  decide
