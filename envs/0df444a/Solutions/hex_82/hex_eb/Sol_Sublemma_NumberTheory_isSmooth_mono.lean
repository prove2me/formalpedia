-- Prove2me | solution 1 for Sublemma.NumberTheory.isSmooth_mono
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:06:04.612356+00:00
-- url     : https://prove2.me/submissions/0ffa18c2-06ae-4c3e-89b1-6c00433a1324

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Definitions.hex_8d.hex_96.Def_Sublemma_NumberTheory_IsSmooth

open Sublemma.NumberTheory

theorem solution {y z : ℝ} (hyz : y ≤ z) {m : ℕ} (h : IsSmooth y m) : IsSmooth z m :=
  fun p hp => (h p hp).trans hyz
