-- Prove2me | solution 2 for Helfgott.etaStar_base_gap_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T13:38:22.487065+00:00
-- url     : https://prove2.me/submissions/5718f57b-2be8-48cb-9dd1-639a55262666
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d7.hex_fd.Thm_Helfgott_etaStar_gap_point2_book
import Theorems.hex_ad.hex_06.Thm_Helfgott_etaStar_gap_character_bound2_book
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (α : AddCircle (1 : ℝ))
    (hαy : α ∈ majorArcs 8 150000 (x / 49))
    (hαx : α ∉ majorArcs 8 150000 x) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := by
  obtain ⟨q, a, hq, hqle, hcop, hlo, hhi⟩ :=
    etaStar_gap_point2_book x hx α hαy hαx
  exact etaStar_gap_character_bound2_book x hx q a hq hqle hcop α hlo hhi