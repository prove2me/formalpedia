-- Prove2me | solution 1 for Helfgott.etaStar_minor_arc_profile_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T02:26:41.290523+00:00
-- url     : https://prove2.me/submissions/4e7e4ffb-bba3-4cc5-a977-2b974fe24104
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Theorems.hex_74.hex_dc.Thm_Helfgott_ghatYbook_mono_level_book
import Theorems.hex_56.hex_f0.Thm_Helfgott_ghatYbook_nonneg_level_book
import Theorems.hex_51.hex_2a.Thm_Helfgott_etaStar_level_bound_x49_book
import Theorems.hex_07.hex_33.Thm_Helfgott_etaStar_level_bound_x_book
open MeasureTheory
open Real
open scoped BigOperators Classical

open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n < r₂ →
        ghatYbook (x / 49) ((n + 1 : ℕ) : ℝ) ≤ ghatYbook (x / 49) (n : ℝ)) ∧
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → 0 ≤ ghatYbook (x / 49) (n : ℝ)) ∧
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → ∀ α ∉ majorArcs 8 n (x / 49),
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) (n : ℝ)) ∧
    (∀ α ∉ majorArcs 8 150000 x,
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) ((150000 : ℕ) : ℝ)) := by
  exact ⟨ghatYbook_mono_level_book x hx r₂ h150 hrange hxy,
    ghatYbook_nonneg_level_book x hx r₂ h150 hrange hxy,
    etaStar_level_bound_x49_book x hx r₂ h150 hrange hxy,
    etaStar_level_bound_x_book x hx r₂ h150 hrange hxy⟩
