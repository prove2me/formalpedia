-- Prove2me | solution 1 for PermutohedronHallSharp.nmp_base_dominance_nine_fourths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:32:53.587425+00:00
-- url     : https://prove2.me/submissions/4f026893-344e-4711-9242-f1439dfce1af

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution (j : Nat) (hj : j ≥ 2) :
    4 * (j + 1) ^ j ≥ 9 * j ^ j := by
  have haux : ∀ k : Nat, k ≥ 2 →
      2 * (j + 1) ^ k ≥ 2 * j ^ k + 2 * k * j ^ (k - 1) + k * (k - 1) * j ^ (k - 2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 2
      · have hm1 : m = 1 := by omega
        rw [hm1]
        show 2 * (j + 1) ^ 2 ≥ 2 * j ^ 2 + 2 * 2 * j ^ 1 + 2 * 1 * j ^ 0
        have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        simp only [Nat.pow_one, Nat.pow_zero]
        omega
      · have hm2 : m ≥ 2 := by omega
        have ihm := ih hm2
        have hp : 2 * (j + 1) ^ (m + 1) = (2 * (j + 1) ^ m) * (j + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        have hstep : (2 * (j + 1) ^ m) * (j + 1) ≥
            (2 * j ^ m + 2 * m * j ^ (m - 1) + m * (m - 1) * j ^ (m - 2)) * (j + 1) :=
          Nat.mul_le_mul_right (j + 1) ihm
        have hjp1 : j ^ (m + 1) = j ^ m * j := Nat.pow_succ j m
        have hjm1 : j ^ (m - 1) * j = j ^ m := by
          rw [← Nat.pow_succ]; exact congrArg (j ^ ·) (by omega)
        have hjm2 : j ^ (m - 2) * j = j ^ (m - 1) := by
          rw [← Nat.pow_succ]; exact congrArg (j ^ ·) (by omega)
        have hexp : (2 * j ^ m + 2 * m * j ^ (m - 1) + m * (m - 1) * j ^ (m - 2)) * (j + 1) =
            2 * (j ^ m * j) + 2 * m * (j ^ (m - 1) * j) + m * (m - 1) * (j ^ (m - 2) * j) +
            (2 * j ^ m + 2 * m * j ^ (m - 1) + m * (m - 1) * j ^ (m - 2)) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
        rw [hjm1, hjm2] at hexp
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : m + 1 - 2 = m - 1 := by omega
        have hcomb1 : 2 * (m + 1) * j ^ m = 2 * m * j ^ m + 2 * j ^ m := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        have hcomb2 : (m + 1) * m * j ^ (m - 1) = m * (m - 1) * j ^ (m - 1) + 2 * m * j ^ (m - 1) := by
          have hm_id : (m + 1) * m = m * (m - 1) + 2 * m := by
            cases m with
            | zero => omega
            | succ r =>
              simp only [Nat.add_sub_cancel]
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
              omega
          rw [hm_id, Nat.add_mul]
        rw [hp, hsub1, hsub2, hjp1, hcomb1, hcomb2]
        omega
  have hmain := haux j hj
  have hjj : j * j ^ (j - 1) = j ^ j := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (j ^ ·) (by omega)
  have hjj2 : j * (j * j ^ (j - 2)) = j ^ j := by
    have h1 : j * j ^ (j - 2) = j ^ (j - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (j ^ ·) (by omega)
    rw [h1, hjj]
  have hquad : 2 * (j * (j - 1) * j ^ (j - 2)) ≥ j ^ j := by
    have h2j : 2 * (j - 1) ≥ j := by omega
    have hmul : (2 * (j - 1)) * (j * j ^ (j - 2)) ≥ j * (j * j ^ (j - 2)) :=
      Nat.mul_le_mul_right (j * j ^ (j - 2)) h2j
    have hrearr : 2 * (j * (j - 1) * j ^ (j - 2)) = (2 * (j - 1)) * (j * j ^ (j - 2)) := by
      rw [Nat.mul_comm j (j - 1), Nat.mul_assoc (j - 1) j, ← Nat.mul_assoc 2 (j - 1)]
    omega
  have h2m : 2 * j * j ^ (j - 1) = 2 * j ^ j := by
    rw [Nat.mul_assoc, hjj]
  omega
