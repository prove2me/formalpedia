-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailLifeAddRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:01:21.699147+00:00
-- url     : https://prove2.me/submissions/a1074ecd-b266-4ef4-a404-dcc7f8debb73

import Mathlib
theorem solution (life : WithTop NNReal) (s : NNReal)
    (hlt : (s : WithTop NNReal) < life) (hne : life ≠ Top.top) :
    ((((life.untopD 0 - s) + s : NNReal) : WithTop NNReal) = life) := by
  cases life with
  | top =>
    simp at hne
  | coe a =>
    have hlt2 : s < a := WithTop.coe_lt_coe.mp hlt
    have hle : s ≤ a := le_of_lt hlt2
    have hsub : (a - s + s : NNReal) = a := tsub_add_cancel_of_le hle
    have hunt : WithTop.untopD (0 : NNReal) ((a : WithTop NNReal)) = a :=
      WithTop.untopD_coe 0 a
    calc ((((WithTop.untopD (0 : NNReal) ((a : WithTop NNReal)) - s) + s : NNReal) : WithTop NNReal))
        = (((a - s + s : NNReal) : WithTop NNReal)) := by rw [hunt]
      _ = ((a : WithTop NNReal)) := by rw [hsub]
