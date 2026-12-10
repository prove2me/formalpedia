-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.ag_handshake
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:28:29.653773+00:00
-- url     : https://prove2.me/submissions/20345e61-463c-49aa-a0e8-af361b54c163

theorem solution (q : Int) :
    (q * q) * (q + 1) = (q * q + q) * q := by
  have h1 : (q * q) * (q + 1) = q * q * q + q * q := by rw [Int.mul_add, Int.mul_one]
  have h2 : (q * q + q) * q = (q * q) * q + q * q := Int.add_mul (q * q) q q
  rw [h1, h2]
