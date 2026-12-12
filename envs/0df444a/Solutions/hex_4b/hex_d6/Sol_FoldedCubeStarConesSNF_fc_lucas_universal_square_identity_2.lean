-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_lucas_universal_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:22:43.433382+00:00
-- url     : https://prove2.me/submissions/f3268c6a-1aad-4e4a-809f-e9faeeae9d0e

theorem solution (k : Nat) :
    let m := 2 ^ (k + 1)
    let p := 2 ^ k + 1
    let q := 2 ^ (k + 1) + 1
    q * p * (m + 2) * (m + q + 1) = (2 * p * q) * (2 * p * q) := by
  intro m p q
  have hm2p : m + 2 = 2 * p := by
    dsimp [m, p]
    rw [Nat.pow_succ]
    omega
  have hm2q : m + q + 1 = 2 * q := by
    dsimp [m, q]
    omega
  rw [hm2p, hm2q]
  calc q * p * (2 * p) * (2 * q)
      = (q * p * 2 * p) * (2 * q) := by rw [← Nat.mul_assoc (q * p) 2 p]
    _ = ((2 * p * q) * p) * (2 * q) := by
        congr 2; rw [Nat.mul_comm q p, Nat.mul_comm (p * q) 2, ← Nat.mul_assoc 2 p q]
    _ = (2 * p * q) * (p * (2 * q)) := Nat.mul_assoc _ p (2 * q)
    _ = (2 * p * q) * (2 * p * q) := by
        congr 1; rw [Nat.mul_comm p (2 * q), Nat.mul_assoc 2 q p, Nat.mul_comm q p, ← Nat.mul_assoc 2 p q]
