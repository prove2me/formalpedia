-- Prove2me | solution 1 for FrontierF131.star_core_schur_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:48:38.718726+00:00
-- url     : https://prove2.me/submissions/e14f08f1-092a-4bc4-bb87-2df96ac535a1

theorem solution (m : Nat) :
    2 ^ (m + 1) * (m + 2) = 2 * (2 ^ m * (m + 2)) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
