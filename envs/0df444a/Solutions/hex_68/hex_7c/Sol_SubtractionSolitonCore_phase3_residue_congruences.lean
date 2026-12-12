-- Prove2me | solution 1 for SubtractionSolitonCore.phase3_residue_congruences
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:54:09.171905+00:00
-- url     : https://prove2.me/submissions/e5d4b91c-d0cb-466f-8a35-674394c4cb1b

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k q : Nat) (hk : 1 ≤ k) :
    (1 ≤ q → (q * (2 * k + 1) * (2 * k - 1) - 1) % (2 * k + 1) = 2 * k) ∧
    (((q * (2 * k + 1) + 2 * k) * (2 * k - 1) - 1) % (2 * k + 1) = 1) := by
  constructor
  · intro hq
    have hmul_pos : 1 ≤ q * (2 * k - 1) := Nat.mul_pos hq (by omega)
    have hfact : q * (2 * k + 1) * (2 * k - 1) =
                 (q * (2 * k - 1) - 1) * (2 * k + 1) + (2 * k + 1) := by
      have ha : q * (2 * k + 1) * (2 * k - 1) = q * (2 * k - 1) * (2 * k + 1) := by
        rw [Nat.mul_right_comm]
      rw [ha]
      have hb := Nat.add_mul (q * (2 * k - 1) - 1) 1 (2 * k + 1)
      have hc : q * (2 * k - 1) - 1 + 1 = q * (2 * k - 1) := by omega
      rw [Nat.one_mul, hc] at hb
      exact hb
    have hsub : q * (2 * k + 1) * (2 * k - 1) - 1 =
                (q * (2 * k - 1) - 1) * (2 * k + 1) + 2 * k := by omega
    rw [hsub, Nat.mul_comm _ (2 * k + 1), Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · cases k with
    | zero => omega
    | succ m =>
      have hsmall : (2 * (m + 1)) * (2 * (m + 1) - 1) =
                    (2 * m) * (2 * (m + 1) + 1) + 2 := by
        have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
        have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2, h3, h1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        omega
      have hterm : (q * (2 * (m + 1) + 1) + 2 * (m + 1)) * (2 * (m + 1) - 1) =
                   (q * (2 * (m + 1) - 1) + 2 * m) * (2 * (m + 1) + 1) + 2 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm q (2 * (m + 1) + 1) (2 * (m + 1) - 1),
            hsmall]
        omega
      have hsub : (q * (2 * (m + 1) + 1) + 2 * (m + 1)) * (2 * (m + 1) - 1) - 1 =
                  (q * (2 * (m + 1) - 1) + 2 * m) * (2 * (m + 1) + 1) + 1 := by omega
      rw [hsub, Nat.mul_comm _ (2 * (m + 1) + 1), Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
