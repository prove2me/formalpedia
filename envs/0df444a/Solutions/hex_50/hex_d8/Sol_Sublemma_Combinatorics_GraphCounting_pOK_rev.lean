-- Prove2me | solution 1 for Sublemma.Combinatorics.GraphCounting.pOK_rev
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T05:17:52.235037+00:00
-- url     : https://prove2.me/submissions/32326724-4fd0-42a0-b4d7-0465f19df789

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Rev
import Definitions.hex_80.hex_ba.Def_Sublemma_GraphCounting_pOK

open Sublemma.Combinatorics.GraphCounting

theorem solution {C : Type*} (R : C → C → Prop) (hR : ∀ a b, R a b ↔ R b a) {n : ℕ}
    (f : Fin n → C) : pOK R (f ∘ Fin.rev) ↔ pOK R f := by
  constructor <;> intro h i j hij <;>
    apply (hR _ _).mpr <;>
    simpa using h (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega)
