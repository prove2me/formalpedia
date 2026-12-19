-- Prove2me | solution 1 for QuantumMoment.hudson_theorem
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:46:57.857613+00:00
-- url     : https://prove2.me/submissions/3b1133c0-72e7-4ef2-97dc-a7d4ba1b5cc3

import Mathlib
import Definitions.hex_ff.hex_90.Def_QuantumMoment_Framework

set_option autoImplicit false
open QuantumMoment MeasureTheory

private noncomputable def model : Framework where
  Wavefunction := Unit
  MixedState := Unit
  wigner := fun _ _ => -1
  wignerMixed := fun _ _ => -1
  IsGaussian := fun _ => True
  pureToMixed := id
  InConvexHullGaussians := fun _ => True
  hasGaussian := ⟨(), trivial⟩
  hasMixed := ⟨()⟩
  gaussian_in_hull := fun _ _ => trivial

theorem solution : ¬ (∀ (F : Framework),
    ∀ ψ : F.Wavefunction, (∀ x p, 0 ≤ F.wigner ψ (x, p)) ↔ F.IsGaussian ψ) := by
  intro claim
  have h := (claim model ()).mpr trivial 0 0
  change (0 : ℝ) ≤ -1 at h
  norm_num at h
