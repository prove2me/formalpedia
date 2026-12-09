-- Prove2me | solution 1 for DistanceThreeEigSwitching.thm3_triangular_exact_det_trace_onset
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:24:22.033529+00:00
-- url     : https://prove2.me/submissions/e9b66cb7-7a70-4025-8915-c75f6a4d4e2e

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem solution :
    (∀ m : Int,
      let h11 : Int := m - 2
      let h22 : Int := (m - 2) * (m - 3)
      let cNum : Int := -(m + 7)
      let cDen : Int := 3 * (m - 5)
      (h11 + h22 = (m - 2) * (m - 2)) ∧
      (8 * (m - 2) * (m - 3) * cDen -
        ((9 * (m - 1) * (m - 1) + (m - 5) * (m - 5)) * cDen + 6 * (m - 1) * (m - 5) * cNum) = 0)) ∧
    (∀ m : Int, m ≥ 6 → (-(m + 7) ≥ -(3 * (m - 5)) ↔ m ≥ 11)) ∧
    (∀ m : Int, m ≥ 6 → (-(m + 7) = -(3 * (m - 5)) ↔ m = 11)) ∧
    (∀ m : Int, m ≥ 11 → 3 * (-(m + 7)) < -(3 * (m - 5))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    dsimp only
    constructor
    · have e1 : (m - 2) * (m - 3) = (m - 2) * (m - 2) - (m - 2) := by
        have : m - 3 = (m - 2) - 1 := by omega
        rw [this, Int.mul_sub, Int.mul_one]
      omega
    · have a1 : (m - 2) * (m - 3) = m * m - 5 * m + 6 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have a2 : (m - 1) * (m - 1) = m * m - 2 * m + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have a3 : (m - 5) * (m - 5) = m * m - 10 * m + 25 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have a4 : 9 * (m - 1) * (m - 1) + (m - 5) * (m - 5) - 8 * (m - 2) * (m - 3) =
          2 * (m - 1) * (m + 7) := by
        have r1 : 9 * (m - 1) * (m - 1) = 9 * ((m - 1) * (m - 1)) := Int.mul_assoc 9 _ _
        have r2 : 8 * (m - 2) * (m - 3) = 8 * ((m - 2) * (m - 3)) := Int.mul_assoc 8 _ _
        have r3 : 2 * (m - 1) * (m + 7) = 2 * ((m - 1) * (m + 7)) := Int.mul_assoc 2 _ _
        have r4 : (m - 1) * (m + 7) = m * m + 6 * m - 7 := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
        rw [r1, r2, r3, a1, a2, a3, r4]
        omega
      have a5 : 6 * (m - 1) * (m - 5) * (-(m + 7)) =
          -(2 * (m - 1) * (m + 7) * (3 * (m - 5))) := by
        rw [Int.mul_neg]
        apply congrArg Neg.neg
        calc 6 * (m - 1) * (m - 5) * (m + 7)
            = (2 * 3) * (m - 1) * (m - 5) * (m + 7) := rfl
          _ = 2 * (m - 1) * 3 * (m - 5) * (m + 7) := by
              rw [Int.mul_right_comm 2 3 (m - 1)]
          _ = 2 * (m - 1) * (3 * (m - 5)) * (m + 7) := by
              rw [Int.mul_assoc (2 * (m - 1)) 3 (m - 5)]
          _ = 2 * (m - 1) * (m + 7) * (3 * (m - 5)) := by
              rw [Int.mul_right_comm (2 * (m - 1)) (3 * (m - 5)) (m + 7)]
      have a6 : (9 * (m - 1) * (m - 1) + (m - 5) * (m - 5)) * (3 * (m - 5)) -
          8 * (m - 2) * (m - 3) * (3 * (m - 5)) =
          2 * (m - 1) * (m + 7) * (3 * (m - 5)) := by
        rw [← Int.sub_mul, a4]
      rw [a5]
      omega
  · intro m hm; constructor <;> (intro h; omega)
  · intro m hm; constructor <;> (intro h; omega)
  · intro m hm; omega
