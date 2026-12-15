-- Prove2me | solution 1 for ElliottHalberstam.elliottHalberstamConjecture_iff_largeConductorTail
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:31:08.696963+00:00
-- url     : https://prove2.me/submissions/0bc3059e-311a-486f-8fae-6e2ebc139e6b

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor
import Theorems.hex_a0.hex_06.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_largeConductor
import Theorems.hex_9d.hex_be.Thm_ElliottHalberstam_largeConductorBound_iff_tail

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧ LargeConductorTail σ θ A B := by
  rw [elliottHalberstamConjecture_iff_largeConductor]
  constructor
  · intro h θ h₁ h₂ A hA
    obtain ⟨B, hB, hb⟩ := h θ h₁ h₂ A hA
    exact ⟨B, hB, (largeConductorBound_iff_tail hσ hA hB.le).mp hb⟩
  · intro h θ h₁ h₂ A hA
    obtain ⟨B, hB, hb⟩ := h θ h₁ h₂ A hA
    exact ⟨B, hB, (largeConductorBound_iff_tail hσ hA hB.le).mpr hb⟩
