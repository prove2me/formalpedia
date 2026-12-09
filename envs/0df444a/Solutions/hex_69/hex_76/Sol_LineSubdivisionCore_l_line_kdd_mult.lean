-- Prove2me | solution 1 for LineSubdivisionCore.l_line_kdd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:48:27.250629+00:00
-- url     : https://prove2.me/submissions/9483d004-b6ed-4b2d-a76d-1a247d2aa2f5

theorem solution (d : Nat) (hd : 3 ≤ d) :
    (2 * d - 2) + ((d - 2) * (d - 2) + 1) + (2 * d - 4) + 1 = d * d := by
  have h1 : (d - 2) * (d - 2) + 4 * d = d * d + 4 := by
    have hsplit : d = (d - 2) + 2 := by omega
    conv => rhs; rw [hsplit]
    have hmul : ((d - 2) + 2) * ((d - 2) + 2) = (d - 2) * (d - 2) + 4 * (d - 2) + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hmul]
    omega
  omega
