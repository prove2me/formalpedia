-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.cayley_bacharach_moduli_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:02:47.984519+00:00
-- url     : https://prove2.me/submissions/21b6fa04-3999-48b1-a0e5-daa754dd4a67

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution :
    3 * (10 - 3) - (4 * 4 - 1) = 6 ∧
    3 * (10 - 3) - (3 * 3 + 3) = 9 ∧
    4 * (15 - 4) - (5 * 5 - 1) = 20 ∧
    (∀ r : Nat, 3 ≤ r → r * ((r + 2) * (r + 1) / 2 - r) > (r + 1) * (r + 1) - 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro r hr
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases h3 : n < 3
    · have hn : n = 2 := by omega
      subst hn
      decide
    · have hn3 : 3 ≤ n := by omega
      have hih := ih hn3
      have hmul : (n + 1 + 2) * (n + 1 + 1) = (n + 2) * (n + 1) + 2 * (n + 2) := by grind
      have hstep : (n + 1 + 2) * (n + 1 + 1) / 2 = (n + 2) * (n + 1) / 2 + (n + 2) := by
        rw [hmul, Nat.mul_comm 2 (n + 2), Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      rw [hstep]
      have ht_ge : n + 2 ≤ (n + 2) * (n + 1) / 2 := by
        have h2 : 2 * (n + 2) ≤ (n + 2) * (n + 1) := by
          rw [Nat.mul_comm 2 (n + 2)]
          exact Nat.mul_le_mul_left (n + 2) (by omega)
        omega
      have h1 : (n + 1) * ((n + 2) * (n + 1) / 2 + (n + 2) - (n + 1)) =
          (n + 1) * ((n + 2) * (n + 1) / 2 + 1) := by congr 1; omega
      have h2 : n * ((n + 2) * (n + 1) / 2 - n) + n * n = n * ((n + 2) * (n + 1) / 2) := by
        have hle : n ≤ (n + 2) * (n + 1) / 2 := by omega
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h3' : (n + 1) * ((n + 2) * (n + 1) / 2 + 1) =
          n * ((n + 2) * (n + 1) / 2) + (n + 2) * (n + 1) / 2 + n + 1 := by grind
      have h4 : (n + 1 + 1) * (n + 1 + 1) - 1 = (n + 1) * (n + 1) - 1 + (2 * n + 3) := by
        have hpos : 1 ≤ (n + 1) * (n + 1) := by
          have : 1 ≤ n + 1 := by omega
          exact Nat.mul_le_mul this this
        grind
      have h5 : 2 * n + 3 ≤ n * n + (n + 2) * (n + 1) / 2 + n + 1 := by
        have hnn : n ≤ n * n := Nat.le_mul_self n
        omega
      omega
