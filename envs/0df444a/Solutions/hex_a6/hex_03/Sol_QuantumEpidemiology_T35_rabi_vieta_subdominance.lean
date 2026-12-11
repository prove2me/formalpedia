-- Prove2me | solution 1 for QuantumEpidemiology.T35_rabi_vieta_subdominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:24.790092+00:00
-- url     : https://prove2.me/submissions/13464630-9422-452c-8ad0-36025a11a12d

import Mathlib

theorem solution (c mu0 : Int) (hlo : c < 2 * mu0) (hhi : mu0 < c) :
    0 < c - mu0 ∧ c - mu0 < mu0 := by omega
