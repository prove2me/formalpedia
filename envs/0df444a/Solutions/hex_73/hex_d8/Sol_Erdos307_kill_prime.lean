-- Prove2me | solution 1 for Erdos307.kill_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:17.515889+00:00
-- url     : https://prove2.me/submissions/2802e0bd-b864-4e60-adc2-254ed4df8e51

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset
theorem solution {ℓ : ℕ} [Fact ℓ.Prime] {α M' : ℤ} (hdvd : (ℓ : ℤ) ∣ α)
    (hM : ¬ IsSquare (M' : ZMod ℓ)) (r : ℤ) : ¬ IsSquare (r * α + M') := by
  rintro ⟨x, hx⟩
  apply hM
  refine ⟨(x : ZMod ℓ), ?_⟩
  have hα : (α : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).2 hdvd
  have := congrArg (fun z : ℤ => (z : ZMod ℓ)) hx
  push_cast at this
  rw [hα, mul_zero, zero_add] at this
  exact this
