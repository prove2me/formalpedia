-- Prove2me | solution 1 for MimoFirCalibration.d3_strict_reducible_and_robust_constants
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T20:59:54.907272+00:00
-- url     : https://prove2.me/submissions/5b4a1487-a0f1-471e-913d-830376303c87

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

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
  first
    | (simp only [mat2Sym, vec2Eq, mat2MulVec, mat2Add, mat2Scale, mat2Mul, qEq, qSub, qAdd, qNeg, qMul, qMk, qOne, qZero, qOfInt]; decide)
    | (simp only [mat3Sym, vec3Eq, mat3MulVec, dot3, qEq, qSub, qAdd, qNeg, qMul, qMk, qOne, qZero, qOfInt]; decide)
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mat2Sym, mat3Sym, vec2Eq, vec3Eq, mat2MulVec, mat3MulVec, dot3, mat2Add, mat2Scale, mat2Mul, qEq, qSub, qAdd, qNeg, qMul, qMk, qOne, qZero, qOfInt] <;> decide)
    | (intro y; simp only [mat3ComposeLinear, mat3QuadPoly, firEntryPoly, evalQPoly, qPolyComposeLinear, qEq, qAdd, qMul, qMk, qOne, qZero, qOfInt, qNeg, qSub, B0_d3, B1_d3, B2_d3, C0_d3, C1_d3, C2_d3]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind)
