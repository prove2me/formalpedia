-- Prove2me | solution 1 for Helfgott.etaStar_base_gap_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T12:49:15.020846+00:00
-- url     : https://prove2.me/submissions/ca95228b-819b-41e2-b646-c10a944d7415
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b3.hex_47.Thm_Helfgott_etaStar_gap_point_book
import Theorems.hex_04.hex_c7.Thm_Helfgott_etaStar_gap_character_bound_book
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (α : AddCircle (1 : ℝ))
    (hαy : α ∈ majorArcs 8 150000 (x / 49))
    (hαx : α ∉ majorArcs 8 150000 x) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := by
  obtain ⟨q, a, hq, hqle, hcop, hδ⟩ :=
    etaStar_gap_point_book x hx α hαy hαx
  exact etaStar_gap_character_bound_book x hx q a hq hqle hcop α hδ
