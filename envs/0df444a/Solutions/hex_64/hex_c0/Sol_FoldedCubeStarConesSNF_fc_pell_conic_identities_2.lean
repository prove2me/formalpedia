-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_pell_conic_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:23:00.043078+00:00
-- url     : https://prove2.me/submissions/cbcf7462-1967-41d0-8898-bff5b6784ad8

theorem solution (m : Nat) :
    5 * ((m + 6) * (m + 6) - 16) = 5 * (m + 2) * (m + 10) ∧
    (5 * m + 6) * (7 * m + 2) = 35 * (m * m) + 52 * m + 12 := by
  constructor
  · have h : (m + 6) * (m + 6) - 16 = (m + 2) * (m + 10) := by
      have ha : (m + 6) * (m + 6) = m * m + 12 * m + 36 := by
        rw [Nat.add_mul m 6, Nat.mul_add m m 6]; omega
      have hb : (m + 2) * (m + 10) = m * m + 12 * m + 20 := by
        rw [Nat.add_mul m 2, Nat.mul_add m m 10]; omega
      omega
    rw [h, Nat.mul_assoc]
  · rw [Nat.add_mul (5 * m) 6, Nat.mul_add (5 * m) (7 * m) 2]
    have h1 : 5 * m * (7 * m) = 35 * (m * m) := by
      rw [Nat.mul_assoc 5 m (7 * m), Nat.mul_left_comm m 7 m, ← Nat.mul_assoc 5 7 (m * m)]
    omega
