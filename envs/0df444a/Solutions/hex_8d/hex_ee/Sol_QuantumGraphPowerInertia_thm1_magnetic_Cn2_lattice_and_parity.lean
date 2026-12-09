-- Prove2me | solution 1 for QuantumGraphPowerInertia.thm1_magnetic_Cn2_lattice_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:33:53.365348+00:00
-- url     : https://prove2.me/submissions/8be145cc-4786-4a79-9483-d1152f08d8ed

import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R
import Theorems.hex_43.hex_a7.Thm_QuantumGraphPowerInertia_two_mul_ne_one

open QuantumGraphPowerInertia

theorem solution (q r j m : Int) (hr : 0 ≤ r ∧ r ≤ 2) :
    let n := 3 * q + r
    ((-4 * n - 1 ≤ 12 * j ∧ 12 * j ≤ -1) → (-q ≤ j ∧ j ≤ -1)) ∧
    ((-q ≤ j ∧ j ≤ -1) → (-4 * n - 1 ≤ 12 * j ∧ 12 * j ≤ -1)) ∧
    (4 * n ≠ 12 * j + 1 + 12 * n * m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hr2 : r ≤ 2 := hr.2
      omega
    · omega
  · intro ⟨h1, h2⟩
    have hr0 : 0 ≤ r := hr.1
    refine ⟨by omega, by omega⟩
  · intro heq
    have hm : 12 * (3 * q + r) * m = 2 * (6 * (3 * q + r) * m) := by
      calc 12 * (3 * q + r) * m = (2 * 6) * (3 * q + r) * m := rfl
        _ = 2 * (6 * (3 * q + r)) * m := by rw [Int.mul_assoc 2 6 (3 * q + r)]
        _ = 2 * (6 * (3 * q + r) * m) := by rw [Int.mul_assoc 2 (6 * (3 * q + r)) m]
    have h4 : 4 * (3 * q + r) = 2 * (2 * (3 * q + r)) := by
      calc 4 * (3 * q + r) = (2 * 2) * (3 * q + r) := rfl
        _ = 2 * (2 * (3 * q + r)) := Int.mul_assoc 2 2 (3 * q + r)
    have h12 : 12 * j = 2 * (6 * j) := by
      calc 12 * j = (2 * 6) * j := rfl
        _ = 2 * (6 * j) := Int.mul_assoc 2 6 j
    have heq2 : 2 * (2 * (3 * q + r)) = 2 * (6 * j + 6 * (3 * q + r) * m) + 1 := by
      calc 2 * (2 * (3 * q + r)) = 4 * (3 * q + r) := h4.symm
        _ = 12 * j + 1 + 12 * (3 * q + r) * m := heq
        _ = 2 * (6 * j) + 1 + 2 * (6 * (3 * q + r) * m) := by rw [h12, hm]
        _ = 2 * (6 * j) + (1 + 2 * (6 * (3 * q + r) * m)) := Int.add_assoc _ _ _
        _ = 2 * (6 * j) + (2 * (6 * (3 * q + r) * m) + 1) := by rw [Int.add_comm 1 _]
        _ = (2 * (6 * j) + 2 * (6 * (3 * q + r) * m)) + 1 := (Int.add_assoc _ _ _).symm
        _ = 2 * (6 * j + 6 * (3 * q + r) * m) + 1 := by rw [← Int.mul_add]
    have hdiff : 2 * (2 * (3 * q + r) - (6 * j + 6 * (3 * q + r) * m)) = 1 := by
      rw [Int.mul_sub, heq2, Int.add_comm, Int.add_sub_cancel]
    exact two_mul_ne_one _ hdiff
