-- Prove2me | solution 1 for EquiangularLinesCore.dim18_to_23_exact_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:32:35.269015+00:00
-- url     : https://prove2.me/submissions/c8ad33b2-9164-486d-b9a1-0025fde85e7a

theorem solution (a d : Int) (ha : 7 ≤ a) (hd1 : 1 ≤ d) (hd2 : d ≤ 23) :
    (61 * (25 - 18) < 18 * (25 - 1) ∧ 18 * (25 - 1) < 62 * (25 - 18)) ∧
    (23 * (25 - 1) = 276 * (25 - 23)) ∧
    (d * (a * a - 1) < 43 * (a * a - d)) := by
  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
  have ha2 : 49 ≤ a * a := by
    have h1 : 0 ≤ (a - 7) * (a + 7) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm 7 a] at h1
    omega
  have h43 : 43 * (a * a - d) - d * (a * a - 1) = (43 - d) * (a * a) - 42 * d := by
    rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_one]; omega
  have hge : 20 * 49 ≤ (43 - d) * (a * a) := by
    have h1 : 20 * 49 ≤ 20 * (a * a) := by
      have hm : 0 ≤ 20 * (a * a - 49) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hm; omega
    have h2 : 20 * (a * a) ≤ (43 - d) * (a * a) := by
      have hm : 0 ≤ (43 - d - 20) * (a * a) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hm; omega
    omega
  omega
