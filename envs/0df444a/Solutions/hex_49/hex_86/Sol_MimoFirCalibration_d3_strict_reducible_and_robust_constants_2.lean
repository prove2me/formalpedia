-- Prove2me | solution 2 for MimoFirCalibration.d3_strict_reducible_and_robust_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:00:01.792182+00:00
-- url     : https://prove2.me/submissions/dcd97aff-2849-42c7-a60c-3d09395546fd

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_83.hex_3e.Thm_MimoFirCalibration_qEq_of_qEqb

open MimoFirCalibration

theorem solution :
    let D0 : Mat3 := ((qOne, qZero, qZero), (qZero, qZero, qZero), (qZero, qZero, qOne))
    let D1 : Mat3 := ((qZero, qZero, qZero), (qZero, qZero, qOne), (qZero, qOne, qZero))
    let e1 : Vec3 := (qOne, qZero, qZero)
    mat3Sym D0 ∧ mat3Sym D1 ∧
    vec3Eq (mat3MulVec D0 e1) e1 ∧
    vec3Eq (mat3MulVec D1 e1) (qZero, qZero, qZero) ∧
    ¬ qEq (dot3 D0.2.1 (D1.1.2.2, D1.2.1.2.2, D1.2.2.2.2))
          (dot3 D1.2.1 (D0.1.2.2, D0.2.1.2.2, D0.2.2.2.2)) ∧
    (153 * 153 * 6 < 4 * 188 * 188) ∧
    (188 * 1 * 10 = 1 * 1880) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ?_, by decide, by decide⟩
  intro h; unfold qEq at h; simp [dot3, qAdd, qMul, qOne, qZero, qOfInt] at h
