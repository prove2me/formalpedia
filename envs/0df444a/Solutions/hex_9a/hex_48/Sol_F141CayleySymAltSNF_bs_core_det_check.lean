-- Prove2me | solution 1 for F141CayleySymAltSNF.bs_core_det_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:19:32.151793+00:00
-- url     : https://prove2.me/submissions/5c393f4b-b418-44f9-9c3f-ad1f9eaab5aa

theorem solution :
    ((-3 : Int) * 4 = -12) ∧
    ((-6 : Int) * (-32) = 192) ∧
    ((-10 : Int) * (-512) = 5120) ∧
    ((-15 : Int) * 16384 = -245760) := by decide
