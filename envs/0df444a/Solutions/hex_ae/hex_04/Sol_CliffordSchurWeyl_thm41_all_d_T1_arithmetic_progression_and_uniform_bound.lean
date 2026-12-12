-- Prove2me | solution 1 for CliffordSchurWeyl.thm41_all_d_T1_arithmetic_progression_and_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:37:53.589481+00:00
-- url     : https://prove2.me/submissions/62187667-6b37-4a1c-b08c-4ef07281441a

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_e0.hex_6f.Thm_CliffordSchurWeyl_mul_ca

open CliffordSchurWeyl

theorem solution (d : Int) (hd : 8 ≤ d) :
    (d * d * (d + 3) * (3 * d + 6) - 16 * (d + 1) * (d + 2) =
     (d + 2) * (d + 4) * (3 * (d * d) - 3 * d - 4)) ∧
    (3 * (d * d * d * d) - 16 * (d * d - 1) = (d * d - 4) * (3 * (d * d) - 4)) ∧
    (d * d * (d - 3) * (3 * d - 6) - 16 * (d - 1) * (d - 2) =
     (d - 4) * (d - 2) * (3 * (d * d) + 3 * d - 4)) ∧
    (63 * (3 * (d * d) + 3 * d - 4) ≤ 53 * (4 * (d * d - 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have c1 : d * d * d * (3 * d) = 3 * (d * d * d * d) := by ac_rfl
    have c2 : d * d * d * 6 = 6 * (d * d * d) := by ac_rfl
    have c3 : d * d * 3 * (3 * d) = 9 * (d * d * d) := by
      calc d * d * 3 * (3 * d) = (3 * 3) * (d * d * d) := by ac_rfl
        _ = 9 * (d * d * d) := rfl
    have c4 : d * d * 3 * 6 = 18 * (d * d) := by
      calc d * d * 3 * 6 = (3 * 6) * (d * d) := by ac_rfl
        _ = 18 * (d * d) := rfl
    have c5 : d * d * (3 * (d * d)) = 3 * (d * d * d * d) := by ac_rfl
    have c6 : d * d * (3 * d) = 3 * (d * d * d) := by ac_rfl
    have c7 : d * 4 * (3 * (d * d)) = 12 * (d * d * d) := by
      calc d * 4 * (3 * (d * d)) = (4 * 3) * (d * d * d) := by ac_rfl
        _ = 12 * (d * d * d) := rfl
    have c8 : d * 4 * (3 * d) = 12 * (d * d) := by
      calc d * 4 * (3 * d) = (4 * 3) * (d * d) := by ac_rfl
        _ = 12 * (d * d) := rfl
    have c9 : 2 * d * (3 * (d * d)) = 6 * (d * d * d) := by
      calc 2 * d * (3 * (d * d)) = (2 * 3) * (d * d * d) := by ac_rfl
        _ = 6 * (d * d * d) := rfl
    have c10 : 2 * d * (3 * d) = 6 * (d * d) := by
      calc 2 * d * (3 * d) = (2 * 3) * (d * d) := by ac_rfl
        _ = 6 * (d * d) := rfl
    have c11 : 16 * d * d = 16 * (d * d) := by ac_rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]; omega
  · simp only [Int.sub_mul, Int.mul_sub]
    have c1 : d * d * (3 * (d * d)) = 3 * (d * d * d * d) := by ac_rfl
    have c2 : d * d * 4 = 4 * (d * d) := by ac_rfl
    have c3 : 4 * (3 * (d * d)) = 12 * (d * d) := by rw [mul_ca]; rfl
    rw [c1, c2, c3]; omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have c1 : d * d * d * (3 * d) = 3 * (d * d * d * d) := by ac_rfl
    have c2 : d * d * d * 6 = 6 * (d * d * d) := by ac_rfl
    have c3 : d * d * 3 * (3 * d) = 9 * (d * d * d) := by
      calc d * d * 3 * (3 * d) = (3 * 3) * (d * d * d) := by ac_rfl
        _ = 9 * (d * d * d) := rfl
    have c4 : d * d * 3 * 6 = 18 * (d * d) := by
      calc d * d * 3 * 6 = (3 * 6) * (d * d) := by ac_rfl
        _ = 18 * (d * d) := rfl
    have c5 : d * d * (3 * (d * d)) = 3 * (d * d * d * d) := by ac_rfl
    have c6 : d * d * (3 * d) = 3 * (d * d * d) := by ac_rfl
    have c7 : d * 2 * (3 * (d * d)) = 6 * (d * d * d) := by
      calc d * 2 * (3 * (d * d)) = (2 * 3) * (d * d * d) := by ac_rfl
        _ = 6 * (d * d * d) := rfl
    have c8 : d * 2 * (3 * d) = 6 * (d * d) := by
      calc d * 2 * (3 * d) = (2 * 3) * (d * d) := by ac_rfl
        _ = 6 * (d * d) := rfl
    have c9 : 4 * d * (3 * (d * d)) = 12 * (d * d * d) := by
      calc 4 * d * (3 * (d * d)) = (4 * 3) * (d * d * d) := by ac_rfl
        _ = 12 * (d * d * d) := rfl
    have c10 : 4 * d * (3 * d) = 12 * (d * d) := by
      calc 4 * d * (3 * d) = (4 * 3) * (d * d) := by ac_rfl
        _ = 12 * (d * d) := rfl
    have c11 : 16 * d * d = 16 * (d * d) := by ac_rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]; omega
  · have hdiff : 53 * (4 * (d * d - 1)) - 63 * (3 * (d * d) + 3 * d - 4) =
        (d - 8) * (23 * d - 5) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : d * (23 * d) = 23 * (d * d) := by ac_rfl
      rw [c1]; omega
    have hpos : 0 ≤ (d - 8) * (23 * d - 5) := Int.mul_nonneg (by omega) (by omega)
    omega
