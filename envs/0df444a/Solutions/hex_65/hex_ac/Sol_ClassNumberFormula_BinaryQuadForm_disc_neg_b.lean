-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.disc_neg_b
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:34:38.519163+00:00
-- url     : https://prove2.me/submissions/7f1de698-2b16-4f1b-87f4-34594664f916

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (f : BinaryQuadForm) :
    (⟨f.a, -f.b, f.c⟩ : BinaryQuadForm).disc = f.disc := by
  simp [BinaryQuadForm.disc]
