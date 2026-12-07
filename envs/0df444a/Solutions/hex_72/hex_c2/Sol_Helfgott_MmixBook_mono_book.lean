-- Prove2me | solution 1 for Helfgott.MmixBook_mono_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T16:30:44.013758+00:00
-- url     : https://prove2.me/submissions/f03f474d-7464-4207-b11b-4dd6a8baaed8

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Theorems.hex_f1.hex_d2.Thm_Helfgott_majorArcs_subset_book
import Theorems.hex_52.hex_b4.Thm_Helfgott_majorArcs_div_book
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

theorem solution {x : ℝ} (hx : 0 < x) (r₀ : ℕ) :
    Monotone (fun n => if n ≤ r₀ then majorArcs 8 n x else majorArcs 8 n (x / κ)) := by
  have hκ : (κ : ℝ) = 49 := rfl
  intro m n hmn
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  dsimp only
  split_ifs with h1 h2 h3
  · exact majorArcs_subset_book (δ₀ := 8) (δ₀' := 8) (r := m) (r' := n)
      (by norm_num) le_rfl hmn' hx
  · rw [majorArcs_div_book (8 : ℝ) n x κ]
    exact majorArcs_subset_book (δ₀ := 8) (δ₀' := 8 * κ) (r := m) (r' := n)
      (by norm_num) (by rw [hκ]; norm_num) hmn' hx
  · omega
  · rw [majorArcs_div_book (8 : ℝ) m x κ, majorArcs_div_book (8 : ℝ) n x κ]
    exact majorArcs_subset_book (δ₀ := 8 * κ) (δ₀' := 8 * κ) (r := m) (r' := n)
      (by rw [hκ]; norm_num) le_rfl hmn' hx
