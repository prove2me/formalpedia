-- Prove2me | solution 1 for Helfgott.etaStar_minor_arc_profile_book_gamma
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T02:37:51.643863+00:00
-- url     : https://prove2.me/submissions/715dce82-51b1-49da-acf3-91986dd6613e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Theorems.hex_88.hex_e4.Thm_Helfgott_ghatYbook_mono_level_book_gamma
import Theorems.hex_2f.hex_39.Thm_Helfgott_ghatYbook_nonneg_level_book_gamma
import Theorems.hex_23.hex_a7.Thm_Helfgott_etaStar_level_bound_x49_book_gamma
import Theorems.hex_32.hex_a0.Thm_Helfgott_etaStar_level_bound_x_book_gamma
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
  exact ⟨ghatYbook_mono_level_book_gamma x hx r₂ h150 hrange hxy,
    ghatYbook_nonneg_level_book_gamma x hx r₂ h150 hrange hxy,
    etaStar_level_bound_x49_book_gamma x hx r₂ h150 hrange hxy,
    etaStar_level_bound_x_book_gamma x hx r₂ h150 hrange hxy⟩
