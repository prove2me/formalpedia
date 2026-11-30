-- Prove2me | solution 1 for MarkovScattering.Spacetime.axialPositiveEigenpair_above_streaming
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:38:33.239182+00:00
-- url     : https://prove2.me/submissions/3118a45d-ea32-4c97-8393-71701b0da35c

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution {γ q E : ℝ} {f : AxialObservable}
    (hγ : 0 < γ) (hf : IsPositiveAxialEigenpair γ q E f) : |q| < E := by
  have hD : ∀ c ∈ Icc (-1 : ℝ) 1, 0 < E - q * c := by
    intro c hc
    obtain ⟨hp, hp', h1, _⟩ := hf c hc
    change γ * (f.2 c - f.1 c) + q * c * f.1 c = (E - γ) * f.1 c at h1
    have hprod : (E - q * c) * f.1 c = γ * f.2 c := by linarith only [h1]
    exact pos_of_mul_pos_left (hprod.symm ▸ mul_pos hγ hp') hp.le
  have hleft := hD (-1) (by constructor <;> norm_num)
  have hright := hD 1 (by constructor <;> norm_num)
  rw [abs_lt]
  constructor <;> linarith only [hleft, hright]
