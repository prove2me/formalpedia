-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.theorem_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T14:06:34.992501+00:00
-- url     : https://prove2.me/submissions/27c7bb4d-d15b-4daf-a0f0-553438c4cfd2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Theorems.hex_01.hex_e1.Thm_TwoChoicesSuffice_KOut_lemma_13
import Theorems.hex_5a.hex_f7.Thm_TwoChoicesSuffice_KOut_lemma_15

open scoped Classical

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) :
    kOutExpect G 2 (fun σ => (crossingCount G (prefixGraph G σ 2) : ℝ)) ≤
      500 * (Fintype.card V : ℝ) := by
  letI : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have h13 := TwoChoicesSuffice.KOut.lemma_13 G
  have h15 := TwoChoicesSuffice.KOut.lemma_15 G
  linarith
