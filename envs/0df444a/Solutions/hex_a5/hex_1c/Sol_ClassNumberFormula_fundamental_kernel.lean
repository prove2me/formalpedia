-- Prove2me | solution 1 for ClassNumberFormula.fundamental_kernel
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:37:15.165881+00:00
-- url     : https://prove2.me/submissions/516787a1-2249-4e92-bf4e-6ebdfc61612d

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (d : ℤ) (hd : IsFundamentalDiscriminant d) :
    ∃ m : ℤ, Squarefree m ∧ m ≠ 0 ∧ m ≠ 1 ∧ quadDisc m = d ∧ (m < 0 ↔ d < 0) := by
  obtain ⟨hd1, ⟨h4, hsq⟩ | ⟨m, rfl, hm4, hsq⟩⟩ := hd
  · refine ⟨d, hsq, ?_, hd1, by simp [quadDisc, h4], Iff.rfl⟩
    rintro rfl; exact not_squarefree_zero hsq
  · refine ⟨m, hsq, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact not_squarefree_zero hsq
    · rintro rfl; omega
    · have : ¬ m % 4 = 1 := by omega
      simp [quadDisc, this]
    · omega
