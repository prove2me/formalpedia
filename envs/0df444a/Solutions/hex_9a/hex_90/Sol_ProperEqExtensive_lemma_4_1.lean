-- Prove2me | solution 1 for ProperEqExtensive.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:26:18.153493+00:00
-- url     : https://prove2.me/submissions/0c917980-fddf-4b03-b9b6-b635a0ea6ddb

import Theorems.hex_bd.hex_7b.Thm_ProperEqExtensive_T57_lemma_4_1_exists
import Theorems.hex_c7.hex_4e.Thm_ProperEqExtensive_T57_lemma_4_1_algorithm

open ProperEqExtensive ProperEqExtensive.T57

theorem solution :
    (∀ (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ), 0 < ε → ε ≤ 2 / 3 →
      ∃ x, T.IsSeqProperBR u ε x ∧ ∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
    ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ (T : TFDP) (u : Fin T.m → ℚ), ∃ P : Fin T.m → List (ℚ × ℕ),
        A (T.enc ++ encRatVec u) = encList encPolyTerms (List.ofFn P) ∧
        T.IsSymbolicSeqProperBR (ratVec u) (fun σ => polyOfTerms (P σ)) :=
  ⟨fun T u ε h1 h2 => lemma_4_1_exists T u ε h1 h2, lemma_4_1_algorithm⟩
