-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kdd_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:48:55.274064+00:00
-- url     : https://prove2.me/submissions/f126a55d-3f24-4c24-8ea7-a3be21f892e9

theorem solution (d : Nat) (hd : 3 ≤ d) :
    (2 * d - 2) + 1 + ((d - 2) * (d - 2) - 1) + (2 * d - 3) + 1 = d * d := by
  have hge : 1 ≤ (d - 2) * (d - 2) := by
    have : 1 ≤ d - 2 := by omega
    exact Nat.mul_le_mul this this
  have h1 : (d - 2) * (d - 2) + 4 * d = d * d + 4 := by
    have hsplit : d = (d - 2) + 2 := by omega
    conv => rhs; rw [hsplit]
    have hmul : ((d - 2) + 2) * ((d - 2) + 2) = (d - 2) * (d - 2) + 4 * (d - 2) + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hmul]
    omega
  omega
