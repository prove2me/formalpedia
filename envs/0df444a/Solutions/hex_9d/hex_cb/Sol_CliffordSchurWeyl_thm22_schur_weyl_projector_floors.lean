-- Prove2me | solution 1 for CliffordSchurWeyl.thm22_schur_weyl_projector_floors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:32:51.204692+00:00
-- url     : https://prove2.me/submissions/14051dc5-ca05-4e7f-81ac-898f0c0f91f4

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (d : Int) :
    (d * (d + 3) - 4 = (d - 1) * (d + 4)) ∧
    (d * (d - 3) - 4 = (d + 1) * (d - 4)) ∧
    (d * d - 4 = (d - 2) * (d + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.mul_add, Int.sub_mul]; omega
  · simp only [Int.mul_sub, Int.add_mul]; omega
  · simp only [Int.sub_mul, Int.mul_add]; omega
