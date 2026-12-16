-- Prove2me | solution 1 for Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_eq
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:00:23.972833+00:00
-- url     : https://prove2.me/submissions/1780f37e-8187-4f2d-ab91-39b7907eda86

import Mathlib
import Theorems.hex_04.hex_b7.Thm_Chemotaxis_M3Counterexample_minimalSensitivitySecondJet_relation

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology

theorem solution :
    minimalSensitivitySecondJet =
      -(6 * Real.pi ^ 4 + 37 * Real.pi ^ 2 + 25) /
        (24 * Real.pi ^ 2 * (Real.pi ^ 2 + 1)) := by
  have hreal := minimalSensitivitySecondJet_relation
  dsimp only at hreal
  unfold minimalChiLin at hreal
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : 1 + Real.pi ^ 2 ≠ 0 := by positivity
  have h4 : 1 + (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  field_simp [hp, h1, h4] at hreal ⊢
  nlinarith [Real.pi_pos]
