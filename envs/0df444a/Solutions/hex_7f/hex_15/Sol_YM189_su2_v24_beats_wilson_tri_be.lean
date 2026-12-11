-- Prove2me | solution 1 for YM189.su2_v24_beats_wilson_tri_be
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:08:23.735421+00:00
-- url     : https://prove2.me/submissions/cf0e0b8b-fa9d-42ab-a2d8-9ca5e85a90ac

theorem solution :
    let p := 2131
    let q := 20000
    -- (a) 9*q^2 > 110*p^2 and 5292 * p^2 * q^2 < (9*q^2 - 110*p^2)^2  <=>  alpha_{V_24}(2131/20000) < 1!
    (110 * p * p < 9 * q * q) ∧
    (5292 * p * p * q * q < (9 * q * q - 110 * p * p) * (9 * q * q - 110 * p * p)) ∧
    -- (b) Strictly > 2.983 * (1/28) (Symanzik BE):
    (p * 28 * 1000 > 2983 * q) ∧
    -- (c) Strictly > 1.168 * (sqrt(3)/19) (1-link Poincare): (19*p*1000)^2 > 3*(1168*q)^2
    ((19 * p * 1000) * (19 * p * 1000) > 3 * (1168 * q) * (1168 * q)) ∧
    -- (d) Strictly > 1.278 * (1/12) (unimproved D_4 Wilson-Tri 1-link BE!):
    (p * 12 * 1000 > 1278 * q) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
