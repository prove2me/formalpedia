-- Prove2me | solution 1 for BesselRatioRiccatiV3.extremal_upper_barrier_strict_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:30:20.411814+00:00
-- url     : https://prove2.me/submissions/d7e21db8-f0cd-43a4-838f-b8e9703728e1

theorem solution
    (n q xN sN : Int) (hn : 0 ≤ n) (hq : 0 < q) :
    let d := 2 * q
    let nuN := 2 * n
    let aN := 2 * n + q
    let b2N := (2 * n + q) * (2 * n + 3 * q)
    let rhsCleared :=
      (2 * nuN + d - 2 * aN) * xN * xN +
      ((2 * nuN + 2 * d) * aN - aN * aN - b2N) * sN +
      2 * b2N * (nuN + d - aN)
    (2 * nuN + d - 2 * aN = 0) ∧
    ((2 * nuN + 2 * d) * aN - aN * aN - b2N = 0) ∧
    (rhsCleared = 2 * q * (2 * n + q) * (2 * n + 3 * q)) ∧
    (0 < rhsCleared) := by
  have hc1 : 2 * (2 * n) + 2 * q - 2 * (2 * n + q) = 0 := by omega
  have hc2 : (2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) -
      (2 * n + q) * (2 * n + 3 * q) = 0 := by grind
  have heq :
      (2 * (2 * n) + 2 * q - 2 * (2 * n + q)) * xN * xN +
      ((2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) -
        (2 * n + q) * (2 * n + 3 * q)) * sN +
      2 * ((2 * n + q) * (2 * n + 3 * q)) * (2 * n + 2 * q - (2 * n + q)) =
      2 * q * (2 * n + q) * (2 * n + 3 * q) := by
    rw [hc1, hc2]; grind
  refine ⟨hc1, hc2, heq, ?_⟩
  have h1 : 0 < 2 * q := by omega
  have h2 : 0 < 2 * n + q := by omega
  have h3 : 0 < 2 * n + 3 * q := by omega
  have h4 : 0 < 2 * q * (2 * n + q) * (2 * n + 3 * q) :=
    Int.mul_pos (Int.mul_pos h1 h2) h3
  rw [heq]; exact h4
