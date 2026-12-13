-- Prove2me | solution 1 for ElliottHalberstam.sum_conj_char_mul_char
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:28.931534+00:00
-- url     : https://prove2.me/submissions/2335d5cf-7a4d-4367-addc-9919930a359e

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (j' j : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') * χ j =
      if IsUnit j' ∧ j' = j then (q.totient : ℂ) else 0 := by
  by_cases hu : IsUnit j'
  · have hc : ∀ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') = χ j'⁻¹ := fun χ ↦ by
      have h1 : χ j'⁻¹ * χ j' = 1 := by
        rw [← map_mul, ZMod.inv_mul_of_unit j' hu, map_one]
      have hn : ‖χ j'‖ = 1 := by
        obtain ⟨u, rfl⟩ := hu; exact χ.unit_norm_eq_one u
      rw [← Complex.inv_eq_conj hn]
      exact (eq_inv_of_mul_eq_one_left h1).symm
    simp_rw [hc]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu j]
    simp [hu]
  · simp [hu, MulChar.map_nonunit _ hu]
