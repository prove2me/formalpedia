-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legendre_rayleigh_below_frob
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:39:44.93643+00:00
-- url     : https://prove2.me/submissions/e87c19a6-efe9-4cda-83a3-0e39d8aa5c92

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_aa.hex_ac.Thm_ExtremalPolynomialGeometry_sq_nonneg

open ExtremalPolynomialGeometry

theorem solution (n : Int) (hn : 1 ≤ n) :
    let lhs := 25 * n * (n + 1) * (n + 2) * (n + 3)
                 * (n ^ 4 + 6 * n ^ 3 + 19 * n ^ 2 + 30 * n - 20) * (n ^ 2 + 3 * n - 1) ^ 2
    let rhs := 6 * (2 * n ^ 6 + 18 * n ^ 5 + 65 * n ^ 4 + 120 * n ^ 3 + 53 * n ^ 2 - 138 * n + 60) ^ 2
    rhs ≤ lhs ∧ ((n = 1 ∨ n = 2) → rhs = lhs) := by
  intro lhs rhs
  refine ⟨?_, ?_⟩
  · by_cases h1 : n = 1
    · subst h1; decide
    · by_cases h2 : n = 2
      · subst h2; decide
      · let m := n - 3
        have hm : 0 ≤ m := by omega
        have hn_eq : n = m + 3 := by omega
        have hfac :
            lhs - rhs
              = (n - 2) * (n - 1)
                * (m ^ 10 + 51 * m ^ 9 + 1154 * m ^ 8 + 15246 * m ^ 7 + 129912 * m ^ 6
                   + 741834 * m ^ 5 + 2844671 * m ^ 4 + 7103829 * m ^ 3
                   + 10724962 * m ^ 2 + 8347140 * m + 2167200) := by
          change 25 * n * (n + 1) * (n + 2) * (n + 3)
                   * (n ^ 4 + 6 * n ^ 3 + 19 * n ^ 2 + 30 * n - 20) * (n ^ 2 + 3 * n - 1) ^ 2
                 - 6 * (2 * n ^ 6 + 18 * n ^ 5 + 65 * n ^ 4 + 120 * n ^ 3 + 53 * n ^ 2 - 138 * n + 60) ^ 2
                 = _
          grind
        have hp2 : 0 ≤ m ^ 2 := sq_nonneg m
        have hp3 : 0 ≤ m ^ 3 := by
          have : m ^ 3 = m * m ^ 2 := by grind
          rw [this]; exact Int.mul_nonneg hm hp2
        have hp4 : 0 ≤ m ^ 4 := by
          have : m ^ 4 = (m ^ 2) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 2)
        have hp5 : 0 ≤ m ^ 5 := by
          have : m ^ 5 = m * m ^ 4 := by grind
          rw [this]; exact Int.mul_nonneg hm hp4
        have hp6 : 0 ≤ m ^ 6 := by
          have : m ^ 6 = (m ^ 3) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 3)
        have hp7 : 0 ≤ m ^ 7 := by
          have : m ^ 7 = m * m ^ 6 := by grind
          rw [this]; exact Int.mul_nonneg hm hp6
        have hp8 : 0 ≤ m ^ 8 := by
          have : m ^ 8 = (m ^ 4) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 4)
        have hp9 : 0 ≤ m ^ 9 := by
          have : m ^ 9 = m * m ^ 8 := by grind
          rw [this]; exact Int.mul_nonneg hm hp8
        have hp10 : 0 ≤ m ^ 10 := by
          have : m ^ 10 = (m ^ 5) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 5)
        have hq : 0 < m ^ 10 + 51 * m ^ 9 + 1154 * m ^ 8 + 15246 * m ^ 7 + 129912 * m ^ 6
                      + 741834 * m ^ 5 + 2844671 * m ^ 4 + 7103829 * m ^ 3
                      + 10724962 * m ^ 2 + 8347140 * m + 2167200 := by omega
        have hprod : 0 ≤ (n - 2) * (n - 1) := Int.mul_nonneg (by omega) (by omega)
        have hpos := Int.mul_nonneg hprod (by omega : 0 ≤ m ^ 10 + 51 * m ^ 9 + 1154 * m ^ 8
                        + 15246 * m ^ 7 + 129912 * m ^ 6 + 741834 * m ^ 5 + 2844671 * m ^ 4
                        + 7103829 * m ^ 3 + 10724962 * m ^ 2 + 8347140 * m + 2167200)
        omega
  · intro h12
    rcases h12 with h1 | h2
    · subst h1; decide
    · subst h2; decide
