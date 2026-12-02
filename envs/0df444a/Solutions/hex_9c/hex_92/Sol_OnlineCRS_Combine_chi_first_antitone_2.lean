-- Prove2me | solution 2 for OnlineCRS.Combine.chi_first_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:53:05.233219+00:00
-- url     : https://prove2.me/submissions/21caa73e-bf66-41b5-8267-670cbb4d9895

import Definitions.hex_52.hex_8e.Def_OnlineCRS_Combine_Combination
set_option autoImplicit false
open OnlineCRS.Combine

/-- The first-argument monotonicity of χₑ used in Lemma 2.11, p. 16. -/
theorem solution {α : Type} [DecidableEq α]
    (e : α) (A B : Finset α) (F F' : Finset (Finset α))
    (h : A ⊆ B) : chi e B F F' → chi e A F F' := by
  intro hχ I hI hG
  exact hχ I (hI.trans h) hG

