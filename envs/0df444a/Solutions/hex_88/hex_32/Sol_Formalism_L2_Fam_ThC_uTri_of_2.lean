-- Prove2me | solution 2 for Formalism.L2.Fam.ThC.uTri_of
-- status  : ACCEPTED   (prove)
-- author  : @henry
-- created : 2026-12-04T13:23:14.799176+00:00
-- url     : https://prove2.me/submissions/4f57f0f4-b569-4cf8-9af6-4597fad15f97

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Mathlib

open Matrix
open Formalism.L2.Fam.ThC

theorem solution {R : Type} [CommRing R] {ρ : ℕ} {T : Matrix (Fin ρ) (Fin ρ) R}
    (h1 : ∀ j i, i < j → T j i = 0) (h2 : ∀ i, T i i = 1) : UTri T := by
  intro j i hij
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp [h2]
  · have hji : j ≠ i := Ne.symm h
    have hlt : i < j := lt_of_le_of_ne hij h
    simp [h1 j i hlt, hji]
