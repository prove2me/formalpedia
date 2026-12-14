-- Prove2me | solution 1 for BuenoPerez2026.tau_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:04:19.371067+00:00
-- url     : https://prove2.me/submissions/b70a09fd-0103-4be8-9a36-3e66c56a4fd5

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (n : ℕ) (hn : 4 ≤ n) : tau n < tau (n + 1) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  unfold tau; push_cast
  have h1 : (n:ℝ) - 2 < Real.sqrt (((n:ℝ)-2)^2+4) := by
    rw [Real.lt_sqrt (by linarith)]; linarith
  have h2 : Real.sqrt (((n:ℝ)+1-2)^2+4) < Real.sqrt (((n:ℝ)-2)^2+4) + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ ((n:ℝ)-2)^2+4 by positivity)]
  linarith


