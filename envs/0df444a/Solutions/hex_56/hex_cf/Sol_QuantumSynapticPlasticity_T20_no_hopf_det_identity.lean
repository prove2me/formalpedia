-- Prove2me | solution 1 for QuantumSynapticPlasticity.T20_no_hopf_det_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:51:12.59169+00:00
-- url     : https://prove2.me/submissions/67b16a36-b4b7-48fb-ae90-c9f55fa18eee

theorem solution (a z gp w : Int) :
    w * (a * z + gp) - a * (w * z) = w * gp := by
  rw [Int.mul_add]
  have h : w * (a * z) = a * (w * z) := Int.mul_left_comm w a z
  omega
