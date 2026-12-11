-- Prove2me | solution 1 for PathJoinMonoid.T02_mat_mul_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:28:37.750093+00:00
-- url     : https://prove2.me/submissions/68039273-ec4f-45ed-8180-24f69d903e43

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (x : Mat2) :
    mul ⟨1, 0, 0, 1⟩ x = x ∧ mul x ⟨1, 0, 0, 1⟩ = x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [mul, Mat2.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega
