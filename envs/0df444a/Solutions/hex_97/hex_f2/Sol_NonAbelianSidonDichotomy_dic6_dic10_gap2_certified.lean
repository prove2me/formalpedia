-- Prove2me | solution 1 for NonAbelianSidonDichotomy.dic6_dic10_gap2_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:58:56.816758+00:00
-- url     : https://prove2.me/submissions/f11257a0-4bc9-4141-ac9f-9f1a2202ebcd

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution :
    IsLSidon (dicOps 6 (by decide)) (fun p => ∃ i : Fin 5, p = dic6Wit i) ∧
    (∀ i j : Fin 5, dic6Wit i = dic6Wit j → i = j) ∧
    IsLSidon (dicOps 10 (by decide)) (fun p => ∃ i : Fin 6, p = dic10Wit i) ∧
    (∀ i j : Fin 6, dic10Wit i = dic10Wit j → i = j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩
    subst hi hj hk hl
    revert i j k l
    decide
  · decide
  · intro a b c d ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩
    subst hi hj hk hl
    revert i j k l
    decide
  · decide
