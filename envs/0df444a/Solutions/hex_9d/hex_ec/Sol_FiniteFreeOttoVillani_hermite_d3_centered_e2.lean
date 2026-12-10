-- Prove2me | solution 1 for FiniteFreeOttoVillani.hermite_d3_centered_e2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:02:59.032542+00:00
-- url     : https://prove2.me/submissions/0a5d50ab-1993-4a2c-9219-ebef36534f1a

theorem solution (l1 l2 l3 p : Int)
    (hsum : l1 + l2 + l3 = 0)
    (hsq : l1 * l1 + l2 * l2 + l3 * l3 = 2 * p) :
    l1 * l2 + l1 * l3 + l2 * l3 = -p := by
  have hexp : (l1 + l2 + l3) * (l1 + l2 + l3)
      = (l1 * l1 + l2 * l2 + l3 * l3) + 2 * (l1 * l2 + l1 * l3 + l2 * l3) := by
    simp only [Int.mul_add, Int.add_mul]
    have h1 : l2 * l1 = l1 * l2 := Int.mul_comm l2 l1
    have h2 : l3 * l1 = l1 * l3 := Int.mul_comm l3 l1
    have h3 : l3 * l2 = l2 * l3 := Int.mul_comm l3 l2
    rw [h1, h2, h3]
    omega
  rw [hsum, hsq] at hexp
  omega
