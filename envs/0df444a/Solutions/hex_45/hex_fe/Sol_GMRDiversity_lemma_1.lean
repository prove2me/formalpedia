-- Prove2me | solution 1 for GMRDiversity.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:57:05.703788+00:00
-- url     : https://prove2.me/submissions/d1550781-fe07-4ac0-ab3f-fdfeb9d1212b

import Mathlib
import Definitions.hex_b7.hex_6b.Def_GMRDiversity_value
import Theorems.hex_dd.hex_8e.Thm_GMRDiversity_lemma_1_display
import Theorems.hex_b3.hex_ea.Thm_GMRDiversity_lemma_1_arith

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive

theorem chk_lemma_1 : ∃ c : ℝ, 0 < c ∧ ∀ n w : ℕ, 2 ≤ n → 1 ≤ w → w ≤ n →
    ∀ (π : LivePoolPolicy n w) (T : ℕ), 2 / 3 ≤ value π T →
      c * ((w : ℝ) + 2 ^ (n - w)) ≤ T := by
  refine ⟨5 / 24, by norm_num, ?_⟩
  intro n w hn hw hwn π T hv
  have h1 := lemma_1_display π T
  obtain ⟨-, h2⟩ := lemma_1_arith n w T (value π T) hn hw hwn h1
  obtain ⟨-, hwT, h3⟩ := h2 (le_trans (by norm_num) hv)
  have hwT' : (w : ℝ) ≤ T := by exact_mod_cast hwT
  nlinarith [hwT', h3]

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_1 := @GMRDiversity.chk_lemma_1
