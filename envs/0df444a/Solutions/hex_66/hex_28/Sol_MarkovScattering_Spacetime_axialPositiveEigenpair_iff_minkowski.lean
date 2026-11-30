-- Prove2me | solution 1 for MarkovScattering.Spacetime.axialPositiveEigenpair_iff_minkowski
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:41:45.057656+00:00
-- url     : https://prove2.me/submissions/484c75e1-a10e-403c-8a9c-32be4fb0a538

import Theorems.hex_a1.hex_91.Thm_MarkovScattering_Spacetime_axialPositiveEigenpair_above_streaming
import Theorems.hex_3a.hex_7b.Thm_MarkovScattering_Spacetime_axialPositiveEigenpair_iff_minkowski_of_above_streaming
import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution {γ q E : ℝ} (hγ : 0 < γ) :
    (∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f) ↔
      0 < E ∧ E ^ 2 - q ^ 2 = γ ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have hE := axialPositiveEigenpair_above_streaming hγ hf
    exact ⟨(abs_nonneg q).trans_lt hE,
      (axialPositiveEigenpair_iff_minkowski_of_above_streaming hγ hE).mp ⟨f, hf⟩⟩
  · rintro ⟨hE, hmass⟩
    have hE' : |q| < E := by
      rw [← sq_lt_sq₀ (abs_nonneg q) hE.le, sq_abs]
      nlinarith only [hmass, sq_pos_of_pos hγ]
    exact (axialPositiveEigenpair_iff_minkowski_of_above_streaming hγ hE').mpr hmass
