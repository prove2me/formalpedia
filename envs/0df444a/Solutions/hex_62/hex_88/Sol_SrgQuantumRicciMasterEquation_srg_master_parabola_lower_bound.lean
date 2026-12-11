-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.srg_master_parabola_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:55:02.178757+00:00
-- url     : https://prove2.me/submissions/45274864-418e-4428-9c6b-fdedc3a93852

import Theorems.hex_51.hex_98.Thm_SrgQuantumRicciMasterEquation_sq_nonneg_int

open SrgQuantumRicciMasterEquation

theorem solution (k lam mu x : Int) :
    4 * (x * x - lam * x) + (2 * k + lam) * mu - 4 * k + 4 * mu
      = (2 * x - lam) * (2 * x - lam) + (2 * k * mu + lam * mu - 4 * k + 4 * mu - lam * lam) ∧
    (2 * x - lam) * (2 * x - lam) ≥ 0 := by
  constructor
  · grind
  · exact sq_nonneg_int (2 * x - lam)
