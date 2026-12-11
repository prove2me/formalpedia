-- Prove2me | solution 1 for RechtReSharp.cheb_VW_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:41:25.856574+00:00
-- url     : https://prove2.me/submissions/c9532b95-e48f-4995-8c6c-1af2927fa2db

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    ((1 + x) * chebV r x = chebT (r + 1) x + chebT r x ∧
     (1 + x) * chebV (r + 1) x = chebT (r + 2) x + chebT (r + 1) x) ∧
    ((1 - x) * chebW r x = chebT r x - chebT (r + 1) x ∧
     (1 - x) * chebW (r + 1) x = chebT (r + 1) x - chebT (r + 2) x) := by
  induction r with
  | zero =>
    simp [chebV, chebW, chebT]
    refine ⟨by grind, by grind⟩
  | succ k ih =>
    have ⟨⟨hV0, hV1⟩, ⟨hW0, hW1⟩⟩ := ih
    have hV2 : chebV (k + 2) x = 2 * x * chebV (k + 1) x - chebV k x := rfl
    have hW2 : chebW (k + 2) x = 2 * x * chebW (k + 1) x - chebW k x := rfl
    have hT2 : chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := rfl
    have hT3 : chebT (k + 3) x = 2 * x * chebT (k + 2) x - chebT (k + 1) x := rfl
    refine ⟨⟨hV1, by grind⟩, ⟨hW1, by grind⟩⟩
