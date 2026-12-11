-- Prove2me | solution 2 for QuantumMorphogenesis.T28_sub_unit_diffusion_breaking_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:24:44.958038+00:00
-- url     : https://prove2.me/submissions/61c37d63-9d39-4f3d-bd1a-1d11e5800f41

theorem solution :
    -- With g1=-1, g2=2, Delta0=3, b-a=9/2, D1=2, D2=1, J=6:
    -- C1 = 2*2 + 1*(-1) - 6*(9/2) = 4 - 1 - 27 = -24, C2 = 2*1 + 6*6 = 38
    -- 4 * C0 * C2 = 4 * 3 * 38 = 456 < 576 = (-24)^2!
    4 * 3 * (2 * 1 + 6 * 6 : Int) < (-24 : Int) * (-24) := by omega
