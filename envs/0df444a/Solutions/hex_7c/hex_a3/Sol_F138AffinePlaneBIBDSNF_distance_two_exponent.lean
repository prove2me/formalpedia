-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.distance_two_exponent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:31:26.433882+00:00
-- url     : https://prove2.me/submissions/4faee30d-378f-4cfd-b618-6a1ed30b3514

theorem solution (q : Int) :
    2 * (q * q - 1) + q = 2 * (q * q) + q - 2 := by
  omega
