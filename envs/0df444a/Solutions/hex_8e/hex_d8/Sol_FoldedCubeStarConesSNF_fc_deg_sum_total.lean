-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_deg_sum_total
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:18:05.993031+00:00
-- url     : https://prove2.me/submissions/1a83a916-0f68-4b39-aaab-d2e658b96efb

theorem solution (d m : Nat) :
    let r := d + 1
    let sum0 := 2 ^ d * (r + m) + (2 ^ d * m) * (r + 1)
    let sum1 := 2 ^ d * (r * m) + (2 ^ d * m) * r
    let sum2 := 2 ^ d * (r + m + r * m) + (2 ^ d * m) * (2 * r + 1)
    sum0 = 2 ^ d * (r * (m + 1) + 2 * m) ∧
    sum1 = 2 ^ d * (2 * r * m) ∧
    sum2 = 2 ^ d * ((3 * d + 5) * m + d + 1) := by
  intro r sum0 sum1 sum2
  have h0 : sum0 = 2 ^ d * (r * (m + 1) + 2 * m) := by
    dsimp [sum0]
    calc 2 ^ d * (r + m) + 2 ^ d * m * (r + 1)
        = 2 ^ d * (r + m) + 2 ^ d * (m * (r + 1)) := by rw [Nat.mul_assoc]
      _ = 2 ^ d * ((r + m) + m * (r + 1)) := by rw [← Nat.mul_add]
      _ = 2 ^ d * (r * (m + 1) + 2 * m) := by
          congr 1
          rw [Nat.mul_add m r 1, Nat.mul_add r m 1, Nat.mul_comm m r]
          omega
  have h1 : sum1 = 2 ^ d * (2 * r * m) := by
    dsimp [sum1]
    calc 2 ^ d * (r * m) + 2 ^ d * m * r
        = 2 ^ d * (r * m) + 2 ^ d * (m * r) := by rw [Nat.mul_assoc]
      _ = 2 ^ d * (r * m + m * r) := by rw [← Nat.mul_add]
      _ = 2 ^ d * (2 * r * m) := by
          congr 1
          rw [Nat.mul_comm m r, Nat.mul_assoc 2 r m]
          omega
  have h2 : sum2 = 2 ^ d * ((3 * d + 5) * m + d + 1) := by
    dsimp [sum2, r]
    calc 2 ^ d * (d + 1 + m + (d + 1) * m) + 2 ^ d * m * (2 * (d + 1) + 1)
        = 2 ^ d * ((d + 1 + m + (d + 1) * m) + m * (2 * (d + 1) + 1)) := by
            rw [Nat.mul_assoc, ← Nat.mul_add]
      _ = 2 ^ d * ((3 * d + 5) * m + d + 1) := by
            congr 1
            have ha : (d + 1) * m = d * m + m := by rw [Nat.add_mul d 1 m, Nat.one_mul]
            have hb : m * (2 * (d + 1) + 1) = 2 * (d * m) + 3 * m := by
              rw [Nat.mul_add m (2 * (d + 1)) 1, Nat.mul_one, Nat.mul_comm m (2 * (d + 1)),
                  Nat.mul_assoc 2 (d + 1) m, ha]
              omega
            have hc : (3 * d + 5) * m = 3 * (d * m) + 5 * m := by
              rw [Nat.add_mul (3 * d) 5 m, Nat.mul_assoc 3 d m]
            omega
  exact ⟨h0, h1, h2⟩
