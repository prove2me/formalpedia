-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_fAlpha_eq_quarter_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:34:51.058384+00:00
-- url     : https://prove2.me/submissions/2105d3e9-44fa-45b6-bc3b-253244758ff9

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_fb.hex_d6.Thm_PriorAgnosticAgg_RegGen_fAlpha_small_eq
import Theorems.hex_0b.hex_1e.Thm_PriorAgnosticAgg_RegGen_fAlpha_mid_eq
import Theorems.hex_35.hex_73.Thm_PriorAgnosticAgg_RegGen_fAlpha_gt_quarter
universe u
namespace PriorAgnosticAgg

theorem RegGen_fAlpha_eq_quarter_iff_aux (α : ℝ) (hα : 0 ≤ α) :
    RegGen.{u} (fAlpha α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := (RegGen_fAlpha_gt_quarter.{u} α hc).2
    rw [h] at this
    exact lt_irrefl _ this
  · intro h
    rcases le_total α (1 / 2) with h' | h'
    · exact RegGen_fAlpha_small_eq.{u} α ⟨hα, h'⟩
    · exact RegGen_fAlpha_mid_eq.{u} α ⟨h', h⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) (hα : 0 ≤ α) :
    RegGen.{u} (fAlpha α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1 :=
  RegGen_fAlpha_eq_quarter_iff_aux α hα
