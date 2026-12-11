-- Prove2me | solution 1 for HigherDimSparseRulers.faceCorner_mem_cube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:39:30.415014+00:00
-- url     : https://prove2.me/submissions/1c9d24fb-5e4d-4d26-b5c0-cc99adfc4de8

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (q : Int) (_hq : 0 < q) (t : Nat → Int)
    (ht0 : 0 < t 0 ∧ t 0 < q)
    (ht : ∀ j, 0 < j → -q < t j ∧ t j < q ∧ t j ≠ 0) :
    ∀ j, 0 < faceCorner q t j + t j ∧ faceCorner q t j + t j < q := by
  intro j
  cases j with
  | zero =>
    simp [faceCorner, ht0.1, ht0.2]
  | succ k =>
    have ⟨hlo, hhi, hne⟩ := ht (k + 1) (Nat.succ_pos k)
    unfold faceCorner
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split
    · omega
    · omega
