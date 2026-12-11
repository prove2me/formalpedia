-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm25_star_cut_upper_bound_with_center
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:01:28.659469+00:00
-- url     : https://prove2.me/submissions/214ea7d8-d79a-41e6-a352-0acf30549009

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (k q : Int) (hk : k ≥ 1) (hq0 : q ≥ 0) (hqk : q ≤ k) :
    (k - q) * (k - q) ≤ (1 + q) * (k * k) := by
  have h1 : (k - q) * (k - q) ≤ k * k := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hk2 : k * k ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : q * (k * k) ≥ 0 := Int.mul_nonneg hq0 hk2
  have h3 : (1 + q) * (k * k) = k * k + q * (k * k) := by grind
  omega
