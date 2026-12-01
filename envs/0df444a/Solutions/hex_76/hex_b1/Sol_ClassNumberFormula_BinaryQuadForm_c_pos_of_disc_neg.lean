-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.c_pos_of_disc_neg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:34:42.718477+00:00
-- url     : https://prove2.me/submissions/ae4dda88-2ad9-4cca-91a8-b90846799d39

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (f : BinaryQuadForm) {d : ℤ} (hf : f.disc = d)
    (hd : d < 0) (ha : 0 < f.a) : 0 < f.c := by
  simp only [BinaryQuadForm.disc] at hf
  nlinarith [sq_nonneg f.b]
