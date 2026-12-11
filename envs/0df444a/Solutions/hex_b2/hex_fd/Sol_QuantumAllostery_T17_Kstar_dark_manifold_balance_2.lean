-- Prove2me | solution 2 for QuantumAllostery.T17_Kstar_dark_manifold_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:17:04.398199+00:00
-- url     : https://prove2.me/submissions/fa0bbbf8-10dc-4669-a4a9-7bdb60b95b94

theorem solution (K gr gp : Int) :
    -(K * gr * ((K - 1) * gp)) + gp * (K - 1) * (K * gr + gp) - gp * ((K - 1) * gp) = 0 := by
  simp only [Int.mul_add]
  have h1 : gp * (K - 1) * (K * gr) = K * gr * ((K - 1) * gp) := by ac_rfl
  have h2 : gp * (K - 1) * gp = gp * ((K - 1) * gp) := by ac_rfl
  rw [h1, h2]
  omega
