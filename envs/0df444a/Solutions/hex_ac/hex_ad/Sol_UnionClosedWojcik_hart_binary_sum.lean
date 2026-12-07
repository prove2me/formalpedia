-- Prove2me | solution 1 for UnionClosedWojcik.hart_binary_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:10:02.181077+00:00
-- url     : https://prove2.me/submissions/f380e849-437a-4e19-92eb-3200d43d4114

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_a9.hex_30.Thm_UnionClosedWojcik_sBin_two_mul
import Theorems.hex_8e.hex_d3.Thm_UnionClosedWojcik_sBin_two_mul_add_one

open UnionClosedWojcik in
theorem solution (n : Nat) :
    ∀ a b : Nat, a + b ≤ n → b ≤ a → sBin a + sBin b + b ≤ sBin (a + b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hsum hba
    cases b with
    | zero => simp [sBin]
    | succ b' =>
      let b := b' + 1
      change sBin a + sBin b + b ≤ sBin (a + b)
      let p := a / 2
      let q := b / 2
      have hqa : a = 2 * p + a % 2 := (Nat.div_add_mod a 2).symm
      have hqb : b = 2 * q + b % 2 := (Nat.div_add_mod b 2).symm
      have hmoda : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hmodb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hmoda with ha0 | ha1 <;> rcases hmodb with hb0 | hb1
      · have hab : a + b = 2 * (p + q) := by omega
        have hap : a = 2 * p := by omega
        have hbq : b = 2 * q := by omega
        rw [hab, hap, hbq, sBin_two_mul, sBin_two_mul, sBin_two_mul]
        have hrec := ih (p + q) (by omega) p q (Nat.le_refl _) (by omega)
        omega
      · have hab : a + b = 2 * (p + q) + 1 := by omega
        have hap : a = 2 * p := by omega
        have hbq : b = 2 * q + 1 := by omega
        rw [hab, hap, hbq, sBin_two_mul, sBin_two_mul_add_one, sBin_two_mul_add_one]
        have h1 := ih (p + (q + 1)) (by omega) p (q + 1) (Nat.le_refl _) (by omega)
        have h2 := ih (p + q) (by omega) p q (Nat.le_refl _) (by omega)
        have heq : p + (q + 1) = (p + q) + 1 := by omega
        rw [heq] at h1
        omega
      · have hab : a + b = 2 * (p + q) + 1 := by omega
        have hap : a = 2 * p + 1 := by omega
        have hbq : b = 2 * q := by omega
        rw [hab, hap, hbq, sBin_two_mul_add_one, sBin_two_mul, sBin_two_mul_add_one]
        have h1 := ih ((p + 1) + q) (by omega) (p + 1) q (Nat.le_refl _) (by omega)
        have h2 := ih (p + q) (by omega) p q (Nat.le_refl _) (by omega)
        have heq : (p + 1) + q = (p + q) + 1 := by omega
        rw [heq] at h1
        omega
      · have hab : a + b = 2 * (p + q + 1) := by omega
        have hap : a = 2 * p + 1 := by omega
        have hbq : b = 2 * q + 1 := by omega
        rw [hab, hap, hbq, sBin_two_mul_add_one, sBin_two_mul_add_one, sBin_two_mul]
        have h1 := ih ((p + 1) + q) (by omega) (p + 1) q (Nat.le_refl _) (by omega)
        have heq1 : (p + 1) + q = p + q + 1 := by omega
        rw [heq1] at h1
        by_cases hcmp : q + 1 ≤ p
        · have h2 := ih (p + (q + 1)) (by omega) p (q + 1) (Nat.le_refl _) hcmp
          have heq2 : p + (q + 1) = p + q + 1 := by omega
          rw [heq2] at h2
          omega
        · have hpeq : p = q := by omega
          have h2 := ih ((q + 1) + p) (by omega) (q + 1) p (Nat.le_refl _) (by omega)
          have heq2 : (q + 1) + p = p + q + 1 := by omega
          rw [heq2] at h2
          omega
