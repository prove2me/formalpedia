-- Prove2me | solution 1 for BkmEntropicCurvature.thm05_t1t2_artanh_half_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:18:32.687483+00:00
-- url     : https://prove2.me/submissions/e9e87c32-fb5d-4fe1-b628-6fa312488202

theorem solution (p q an ad : Int)
    (hp : p > 0) (hq : q > p) (hgt : an * q > ad * p) :
    (q * (an * q - ad * p) > 0) /\
    (an * p * p * q - (ad * p * q * q - an * (q * q - p * p) * q) = q * (an * q - ad * p) * q) := by
  have hdiff : an * q - ad * p > 0 := by omega
  have hpos : q * (an * q - ad * p) > 0 := Int.mul_pos (by omega) hdiff
  exact ⟨hpos, by grind⟩
