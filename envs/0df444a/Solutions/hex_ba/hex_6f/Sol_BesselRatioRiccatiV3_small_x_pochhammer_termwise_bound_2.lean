-- Prove2me | solution 2 for BesselRatioRiccatiV3.small_x_pochhammer_termwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:32:47.004172+00:00
-- url     : https://prove2.me/submissions/a94898d3-29e1-4b7b-92f4-bde69a643523

theorem solution (n q : Int) (k : Nat) (hn : 0 ≤ n) (hq : 0 < q) :
    (n + q ≤ n + ((k + 1 : Nat) : Int) * q) ∧
    (0 < n + ((k + 1 : Nat) : Int) * q) ∧
    ((n + q) * (n + 2 * q) ≤ (n + ((k + 1 : Nat) : Int) * q) * (n + ((k + 2 : Nat) : Int) * q)) := by
  have h1 : n + q ≤ n + ((k + 1 : Nat) : Int) * q := by
    have : 1 * q ≤ ((k + 1 : Nat) : Int) * q := by
      have : 0 ≤ (((k + 1 : Nat) : Int) - 1) * q := Int.mul_nonneg (by omega) (by omega)
      grind
    omega
  have h2 : n + 2 * q ≤ n + ((k + 2 : Nat) : Int) * q := by
    have : 2 * q ≤ ((k + 2 : Nat) : Int) * q := by
      have : 0 ≤ (((k + 2 : Nat) : Int) - 2) * q := Int.mul_nonneg (by omega) (by omega)
      grind
    omega
  refine ⟨h1, by omega, ?_⟩
  exact Int.mul_le_mul h1 h2 (by omega) (by omega)
