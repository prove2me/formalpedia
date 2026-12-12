-- Prove2me | solution 2 for NonAbelianSidonDichotomy.dic6_dic10_gap2_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:03:31.497207+00:00
-- url     : https://prove2.me/submissions/f16acb8b-34e0-4a0f-87ee-208e296fa776

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_28.hex_b5.Thm_NonAbelianSidonDichotomy_isLSidon_of_enum

open NonAbelianSidonDichotomy

theorem solution :
    IsLSidon (dicOps 6 (by decide)) (fun p => ∃ i : Fin 5, p = dic6Wit i) ∧
    (∀ i j : Fin 5, dic6Wit i = dic6Wit j → i = j) ∧
    IsLSidon (dicOps 10 (by decide)) (fun p => ∃ i : Fin 6, p = dic10Wit i) ∧
    (∀ i j : Fin 6, dic10Wit i = dic10Wit j → i = j) := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · exact isLSidon_of_enum (dicOps 6 (by decide)) dic6Wit (by decide)
  · exact isLSidon_of_enum (dicOps 10 (by decide)) dic10Wit (by decide)
