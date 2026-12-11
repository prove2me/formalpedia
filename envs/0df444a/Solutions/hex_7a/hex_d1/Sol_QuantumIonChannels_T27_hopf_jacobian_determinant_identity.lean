-- Prove2me | solution 1 for QuantumIonChannels.T27_hopf_jacobian_determinant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:21:15.435613+00:00
-- url     : https://prove2.me/submissions/a6bf4d1e-907d-46d8-8bb7-142d39b39940

theorem solution (S_minus_lam gK_gam tau : Int)
    (hHopf : tau * S_minus_lam = 1) :
    tau * (gK_gam - S_minus_lam) = tau * gK_gam - 1 := by
  rw [Int.mul_sub, hHopf]
