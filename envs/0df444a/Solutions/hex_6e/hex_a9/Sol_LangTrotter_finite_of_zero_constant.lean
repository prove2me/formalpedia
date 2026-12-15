-- Prove2me | solution 1 for LangTrotter.finite_of_zero_constant
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:00:53.944036+00:00
-- url     : https://prove2.me/submissions/d61efccc-c71f-4a0b-96f7-bcdd71a35ba4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_d7.hex_cf.Def_LangTrotter
import Theorems.hex_a8.hex_86.Thm_LangTrotter_finite_modulus_obstruction_count_and_constant
import Theorems.hex_33.hex_2e.Thm_LangTrotter_zero_constant_has_obstructing_modulus

open LangTrotter

theorem solution (A B a : ℤ) (hΔ : discriminant A B ≠ 0) (hNC : NonCM A B)
    (hC : langTrotterConstant A B a = 0) : ∃ K : ℕ, ∀ N : ℕ, count A B a N ≤ K := by
  classical
  obtain ⟨m, hm, obstruct⟩ := LangTrotter.zero_constant_has_obstructing_modulus A B a hΔ hNC hC
  have h := (LangTrotter.finite_modulus_obstruction_count_and_constant A B a m hm obstruct).1
  exact ⟨m.primeFactors.card, fun N => (h N).le.trans (Finset.card_filter_le _ _)⟩
