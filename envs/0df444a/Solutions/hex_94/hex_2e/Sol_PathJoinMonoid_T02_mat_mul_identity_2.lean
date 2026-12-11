-- Prove2me | solution 2 for PathJoinMonoid.T02_mat_mul_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:28:41.439733+00:00
-- url     : https://prove2.me/submissions/f80fb4b8-8d33-4da4-bd20-6925258b4d55

import Mathlib
import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (x : Mat2) :
    mul ⟨1, 0, 0, 1⟩ x = x ∧ mul x ⟨1, 0, 0, 1⟩ = x := by
  cases x
  simp [mul]
