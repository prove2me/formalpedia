-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.ud_square_energy_duality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:14:22.799017+00:00
-- url     : https://prove2.me/submissions/51a11f63-ce8f-4f2e-94ca-678125ee003f

theorem solution (sp sm d m n : Int) (hsum : sp + sm = 2 * d * m) :
    d * (n - 1) ≤ sm ↔ sp ≤ d * (2 * m - n + 1) := by
  have h : d * (2 * m - n + 1) = 2 * d * m - d * (n - 1) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_one]
    have c : d * (2 * m) = 2 * d * m := by rw [Int.mul_left_comm d 2 m, ← Int.mul_assoc 2 d m]
    omega
  constructor
  · intro h1; omega
  · intro h2; omega
