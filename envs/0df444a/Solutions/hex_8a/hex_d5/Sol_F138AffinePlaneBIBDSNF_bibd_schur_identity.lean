-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.bibd_schur_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:28:58.236076+00:00
-- url     : https://prove2.me/submissions/df3798cf-e99f-40f0-83b3-4c11ebc088af

theorem solution (r k lam v : Int)
    (h : lam * (v - 1) = r * (k - 1)) :
    r * k - r + lam = lam * v := by
  have h1 : lam * (v - 1) = lam * v - lam := by rw [Int.mul_sub, Int.mul_one]
  have h2 : r * (k - 1) = r * k - r := by rw [Int.mul_sub, Int.mul_one]
  omega
