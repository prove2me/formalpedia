-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.fact_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:37:58.435899+00:00
-- url     : https://prove2.me/submissions/30d5c3ce-b10b-4c50-b981-ecbe0da795b0

import Mathlib

theorem solution (a b c d : ℤ) (h : a = b + c + d + 0 + 0) : a = b + c + d := by
  omega
