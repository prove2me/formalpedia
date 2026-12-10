-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.coxeter_tracial_saturation_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:58:57.913302+00:00
-- url     : https://prove2.me/submissions/b49927ee-8c36-4abb-8ab0-80b9762a0bf5

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (w_min kappa : Int)
    (hw : 0 < w_min) (hge : w_min * w_min ≥ kappa * w_min) :
    kappa ≤ w_min := by
  cases Int.le_total kappa w_min with
  | inl h => exact h
  | inr hgt =>
    have h1 : 0 ≤ (kappa - w_min) * w_min := Int.mul_nonneg (by omega) (by omega)
    have h2 : (kappa - w_min) * w_min = kappa * w_min - w_min * w_min := by grind
    have h3 : (kappa - w_min) * w_min = 0 := by omega
    cases Int.mul_eq_zero.mp h3 with
    | inl h4 => omega
    | inr h5 => omega
