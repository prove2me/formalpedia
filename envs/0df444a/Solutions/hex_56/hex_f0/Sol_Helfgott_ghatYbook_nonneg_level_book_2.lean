-- Prove2me | solution 2 for Helfgott.ghatYbook_nonneg_level_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T03:22:03.275944+00:00
-- url     : https://prove2.me/submissions/9302b404-691a-4d64-97a2-c49d513360b8

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Theorems.hex_2c.hex_f7.Thm_Helfgott_ghatYbook_nonneg
open MeasureTheory
open Real
open scoped BigOperators Classical

open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → 0 ≤ ghatYbook (x / 49) (n : ℝ)) := by
  intro n hn _hnr
  have hz1 : (1 : ℝ) ≤ x / 49 := by
    norm_num at hx ⊢
    nlinarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 150000) hn)
  exact ghatYbook_nonneg hz1 hnpos
