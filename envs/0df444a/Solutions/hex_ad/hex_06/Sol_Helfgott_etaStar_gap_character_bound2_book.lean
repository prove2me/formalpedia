-- Prove2me | solution 1 for Helfgott.etaStar_gap_character_bound2_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T14:33:00.376421+00:00
-- url     : https://prove2.me/submissions/afc6daf6-fd2a-4cc3-87eb-7acf0d639e5d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6f.hex_92.Thm_Helfgott_etaStar_char_core2_book
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (hcop : IsCoprime a (q : ℤ)) (α : AddCircle (1 : ℝ))
    (hlo : (600000 : ℝ) / (49 * (q : ℝ)) ≤
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49))
    (hhi : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) :=
  etaStar_char_core2_book x hx q a hq hqle hcop α hlo hhi