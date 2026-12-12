-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.extremal_formula_eq_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:48:25.332172+00:00
-- url     : https://prove2.me/submissions/3ed65135-645a-48aa-a22b-8ea89227efa0

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (n : Nat) (hn : 2 ≤ n) :
    ((n - 2) * (n - 2)) / 8 = (((n + 1) / 2 - 1) * (n / 2 - 1)) / 2 := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  cases hmod with
  | inl hev =>
    have hk : n = 2 * (n / 2) := by omega
    have hm1 : 1 ≤ n / 2 := by omega
    generalize n / 2 = m at hk hm1 ⊢
    have h1 : (2 * m + 1) / 2 - 1 = m - 1 := by omega
    have h2 : 2 * m - 2 = 2 * (m - 1) := by omega
    rw [hk, h1, h2]
    have hsq : 2 * (m - 1) * (2 * (m - 1)) = 4 * ((m - 1) * (m - 1)) := by
      rw [Nat.mul_assoc 2 (m - 1) (2 * (m - 1)), ← Nat.mul_assoc (m - 1) 2 (m - 1),
          Nat.mul_comm (m - 1) 2, Nat.mul_assoc 2 (m - 1) (m - 1), ← Nat.mul_assoc 2 2]
    rw [hsq]
    omega
  | inr hodd =>
    have hk : n = 2 * (n / 2) + 1 := by omega
    have hm1 : 1 ≤ n / 2 := by omega
    generalize n / 2 = m at hk hm1 ⊢
    have h1 : (2 * m + 1 + 1) / 2 - 1 = m := by omega
    have h2 : 2 * m + 1 - 2 = 2 * (m - 1) + 1 := by omega
    rw [hk, h1, h2]
    have hsq : (2 * (m - 1) + 1) * (2 * (m - 1) + 1) = 4 * (m * (m - 1)) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h1' : 2 * (m - 1) * (2 * (m - 1)) = 4 * ((m - 1) * (m - 1)) := by
        rw [Nat.mul_assoc 2 (m - 1) (2 * (m - 1)), ← Nat.mul_assoc (m - 1) 2 (m - 1),
            Nat.mul_comm (m - 1) 2, Nat.mul_assoc 2 (m - 1) (m - 1), ← Nat.mul_assoc 2 2]
      have h2' : m * (m - 1) = (m - 1) * (m - 1) + (m - 1) := by
        have hm : (m - 1) + 1 = m := by omega
        have h := Nat.add_mul (m - 1) 1 (m - 1)
        rw [hm, Nat.one_mul] at h
        exact h
      rw [h1', h2']
      omega
    rw [hsq]
    omega
