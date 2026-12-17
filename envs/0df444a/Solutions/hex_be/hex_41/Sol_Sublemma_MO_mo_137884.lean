-- Prove2me | solution 1 for Sublemma.MO.mo_137884
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:46.111601+00:00
-- url     : https://prove2.me/submissions/64220d46-df54-4f92-bf24-66f188b1ff4d

import Mathlib
import Definitions.hex_3a.hex_cd.Def_Sublemma_Rem_mo_137884

set_option autoImplicit false

open Problem

open Problem

theorem solution :
    images = insert (0,0) candidates ∧ candidates.card = 6 ∧
    (∀ v ∈ candidates, ∃ u ∈ weights, ∀ p ∈ images,
      p ≠ v → supports u p < supports u v) ∧
    (1,0) ∈ candidates ∧ (-1,0) ∈ candidates := by
  unfold images candidates weights project supports
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
