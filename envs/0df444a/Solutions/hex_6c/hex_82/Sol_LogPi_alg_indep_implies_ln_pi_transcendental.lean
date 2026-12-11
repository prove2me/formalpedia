-- Prove2me | solution 1 for LogPi.alg_indep_implies_ln_pi_transcendental
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:19:42.311847+00:00
-- url     : https://prove2.me/submissions/9e168b6d-b41c-4cfc-b6ff-c013d645f784

import Mathlib

theorem solution : AlgebraicIndependent ℚ (![Real.pi, Real.log Real.pi] : Fin 2 → ℝ) → Transcendental ℚ (Real.log Real.pi) := by
  intro h
  simpa using h.transcendental 1
