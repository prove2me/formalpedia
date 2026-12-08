-- Prove2me | solution 1 for LineGraphCore.triangular_even_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:40:28.065666+00:00
-- url     : https://prove2.me/submissions/50cdc851-e520-4230-adf0-930c5cdc5d80

theorem solution (k : Nat) (hk : 3 ≤ k) :
    let n := 2 * k
    let M := n * (n - 1) / 2
    (n - 2) + (M - 2 * n + 3) + (n - 2) + 1 = M := by
  dsimp only
  have hM : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
    have h1 : (2 * k) * (2 * k - 1) = 2 * (k * (2 * k - 1)) := Nat.mul_assoc 2 k (2 * k - 1)
    rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hM]
  have hge : 2 * (2 * k) ≤ k * (2 * k - 1) := by
    have h4 : 4 ≤ 2 * k - 1 := by omega
    calc
      2 * (2 * k) = k * 4 := by omega
      _ ≤ k * (2 * k - 1) := Nat.mul_le_mul_left k h4
  omega
