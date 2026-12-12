-- Prove2me | solution 1 for SandpileSharpHessianExt.quantitative_barrier_triangle_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:20:21.730659+00:00
-- url     : https://prove2.me/submissions/152cacb5-053b-4dc7-a0ef-3305471da9ec

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_e0.hex_8a.Thm_SandpileSharpHessianExt_int_sq_nonneg

open SandpileSharpHessianExt

theorem solution :
    -- (1) Sharp threshold M < r^2 implies nonempty triangle (at scale K = 2*r, s = 1 > 0):
    (∀ (r M : Int), 1 ≤ r → 0 ≤ M → M < r * r →
      let r' := 2 * r * r
      let M' := 4 * r * r * M
      0 < 2 * r' - 1 ∧ 4 * M' < (2 * r' - 1) * (2 * r' - 1)) ∧
    -- (2) Strengthened threshold M < r^2 / 4 implies half-triangle containment for all 0 < s <= r:
    (∀ (r M s : Int), 1 ≤ r → 0 ≤ M → 4 * M < r * r → 0 < s → s ≤ r →
      s < 2 * r ∧ 4 * M < (2 * r - s) * (2 * r - s)) ∧
    -- (3) For every s < 2*r with 4*M < (2*r - s)^2, an admissible P_2 barrier (4c+eps < S) separates the hypotenuse:
    (∀ (r M s : Int), 0 ≤ M → 0 < s → s < 2 * r → 4 * M < (2 * r - s) * (2 * r - s) →
      ∃ (S c ε : Int), 1 ≤ S ∧ 0 < c ∧ 0 < ε ∧ 4 * c + ε < S ∧
        (∀ d : Int, -c * (d - s) * (d - s) ≤ 0) ∧
        (∀ y : Int, -c * (y - s) * (y - s) ≤ 0) ∧
        (∀ d y : Int, 0 ≤ d → 0 ≤ y → d + y = 2 * r →
          -c * (d + y - s) * (d + y - s) - ε * d * y < -S * M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r M hr hM hlt
    have hr2 : 1 ≤ r * r := Int.mul_le_mul hr hr (by omega) (by omega)
    have hdiff : 1 ≤ r * r - M := by omega
    have hr2_eq : 2 * r * r = 2 * (r * r) := Int.mul_assoc 2 r r
    have hstep : 16 * (r * r) ≤ 16 * (r * r) * (r * r - M) := by
      have := Int.mul_le_mul_of_nonneg_left hdiff (by omega : (0 : Int) ≤ 16 * (r * r))
      omega
    have hexp1 : 16 * (r * r) * (r * r - M) = 16 * (r * r) * (r * r) - 16 * (r * r) * M :=
      Int.mul_sub (16 * (r * r)) (r * r) M
    have hexp2 : (2 * (2 * r * r) - 1) * (2 * (2 * r * r) - 1) =
        16 * (r * r) * (r * r) - 8 * (r * r) + 1 := by
      have ha : 2 * (2 * r * r) = 4 * (r * r) := by rw [hr2_eq]; omega
      rw [ha]
      have hb : (4 * (r * r) - 1) * (4 * (r * r) - 1) =
          (4 * (r * r)) * (4 * (r * r)) - 4 * (r * r) - (4 * (r * r) - 1) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
      have hc : (4 * (r * r)) * (4 * (r * r)) = 16 * (r * r) * (r * r) := by
        rw [← Int.mul_assoc (4 * (r * r)) 4 (r * r),
            Int.mul_comm (4 * (r * r)) 4,
            ← Int.mul_assoc 4 4 (r * r)]
        rfl
      omega
    have hexp3 : 4 * (4 * r * r * M) = 16 * (r * r) * M := by
      have h1 : 4 * r * r = 4 * (r * r) := Int.mul_assoc 4 r r
      rw [h1, ← Int.mul_assoc 4 (4 * (r * r)) M, ← Int.mul_assoc 4 4 (r * r)]
      rfl
    constructor <;> omega
  · intro r M s hr hM hlt hs hsle
    have hge : r ≤ 2 * r - s := by omega
    have hsq : r * r ≤ (2 * r - s) * (2 * r - s) := Int.mul_le_mul hge hge (by omega) (by omega)
    exact ⟨by omega, by omega⟩
  · intro r M s hM hs hlt h4M
    let A : Int := (2 * r - s) * (2 * r - s)
    have hA_pos : 1 ≤ A := by
      have h1 : 1 ≤ 2 * r - s := by omega
      exact Int.mul_le_mul h1 h1 (by omega) (by omega)
    refine ⟨8 * A, 2 * A - 1, 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro d
      have hsq : 0 ≤ (d - s) * (d - s) := int_sq_nonneg (d - s)
      have hmul : 0 ≤ (2 * A - 1) * ((d - s) * (d - s)) := Int.mul_nonneg (by omega) hsq
      have hassoc : -(2 * A - 1) * (d - s) * (d - s) = -((2 * A - 1) * ((d - s) * (d - s))) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
      omega
    · intro y
      have hsq : 0 ≤ (y - s) * (y - s) := int_sq_nonneg (y - s)
      have hmul : 0 ≤ (2 * A - 1) * ((y - s) * (y - s)) := Int.mul_nonneg (by omega) hsq
      have hassoc : -(2 * A - 1) * (y - s) * (y - s) = -((2 * A - 1) * ((y - s) * (y - s))) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
      omega
    · intro d y hd hy hdy
      have hdy_nonneg : 0 ≤ d * y := Int.mul_nonneg hd hy
      have hsub : d + y - s = 2 * r - s := by omega
      rw [hsub]
      have hmul_lt : 8 * A * M < (2 * A - 1) * A := by
        have h4M_le : 4 * M ≤ A - 1 := by omega
        have h1 : 2 * A * (4 * M) ≤ 2 * A * (A - 1) :=
          Int.mul_le_mul_of_nonneg_left h4M_le (by omega)
        have h2 : 2 * A * (4 * M) = 8 * A * M := by
          rw [← Int.mul_assoc (2 * A) 4 M, Int.mul_comm (2 * A) 4, ← Int.mul_assoc 4 2 A]
          rfl
        have h3 : 2 * A * (A - 1) = 2 * A * A - 2 * A := by
          rw [Int.mul_sub, Int.mul_one]
        have h4 : (2 * A - 1) * A = 2 * A * A - A := by
          rw [Int.sub_mul, Int.one_mul]
        omega
      have hassoc : -(2 * A - 1) * (2 * r - s) * (2 * r - s) = -((2 * A - 1) * A) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
      have hneg8 : -(8 * A) * M = -(8 * A * M) := Int.neg_mul (8 * A) M
      have h1dy : 1 * d * y = d * y := by rw [Int.one_mul]
      omega
