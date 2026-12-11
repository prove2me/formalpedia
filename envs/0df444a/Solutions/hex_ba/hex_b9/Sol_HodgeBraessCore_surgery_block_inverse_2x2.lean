-- Prove2me | solution 1 for HodgeBraessCore.surgery_block_inverse_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:55:50.4104+00:00
-- url     : https://prove2.me/submissions/6ceb6da1-9137-425b-ae7c-95febc148ad0

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (a u alpha : Int) :
    let m11 := surgeryMatrix11 a u
    let m12 := surgeryMatrix12 alpha u
    let m22 := surgeryMatrix22 alpha
    let i11 := alpha * alpha
    let i12 := -(alpha * u)
    let i22 := a + u * u
    m11 * i11 + m12 * i12 = a * alpha * alpha ∧
    m11 * i12 + m12 * i22 = 0 ∧
    m12 * i11 + m22 * i12 = 0 ∧
    m12 * i12 + m22 * i22 = a * alpha * alpha := by
  dsimp only [surgeryMatrix11, surgeryMatrix12, surgeryMatrix22]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (a + u * u) * (alpha * alpha) = a * alpha * alpha + u * u * (alpha * alpha) := by
      rw [Int.add_mul, Int.mul_assoc a alpha alpha]
    have h2 : alpha * u * -(alpha * u) = -(u * u * (alpha * alpha)) := by
      rw [Int.mul_neg]
      have h3 : alpha * u * (alpha * u) = u * u * (alpha * alpha) := by
        calc alpha * u * (alpha * u)
            = u * alpha * (u * alpha) := by rw [Int.mul_comm alpha u]
          _ = u * (alpha * (u * alpha)) := by rw [Int.mul_assoc]
          _ = u * ((u * alpha) * alpha) := by rw [Int.mul_comm alpha (u * alpha)]
          _ = u * (u * (alpha * alpha)) := by rw [Int.mul_assoc u alpha alpha]
          _ = u * u * (alpha * alpha) := by rw [← Int.mul_assoc]
      rw [h3]
    rw [h1, h2]; omega
  · rw [Int.mul_neg, Int.add_mul, Int.mul_add]
    have h1 : a * (alpha * u) = alpha * u * a := Int.mul_comm a (alpha * u)
    have h2 : u * u * (alpha * u) = alpha * u * (u * u) := Int.mul_comm (u * u) (alpha * u)
    rw [h1, h2]; omega
  · rw [Int.mul_neg]
    have h1 : alpha * u * (alpha * alpha) = alpha * alpha * (alpha * u) := Int.mul_comm _ _
    rw [h1]; omega
  · rw [Int.mul_neg, Int.mul_add]
    have h1 : alpha * alpha * a = a * alpha * alpha := by
      rw [Int.mul_comm (alpha * alpha) a, ← Int.mul_assoc]
    have h2 : alpha * u * (alpha * u) = alpha * alpha * (u * u) := by
      calc alpha * u * (alpha * u)
          = alpha * (u * (alpha * u)) := by rw [Int.mul_assoc]
        _ = alpha * (alpha * u * u) := by rw [Int.mul_comm u (alpha * u)]
        _ = alpha * (alpha * (u * u)) := by rw [Int.mul_assoc alpha u u]
        _ = alpha * alpha * (u * u) := by rw [← Int.mul_assoc]
    rw [h1, h2]; omega
