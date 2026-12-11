-- Prove2me | solution 1 for QuantumAllostery.T35_equilibrium_N1_taylor_suppression
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:15:44.577707+00:00
-- url     : https://prove2.me/submissions/786a4829-5618-44b4-9501-f453b9c01880


theorem solution (u : Int) (hu : 0 < u) :
    6 + u * u < 6 + 3 * (u * u) := by
  have := Int.mul_pos hu hu
  omega
