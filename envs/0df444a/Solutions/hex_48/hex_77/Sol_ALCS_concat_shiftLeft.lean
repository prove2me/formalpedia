-- Prove2me | solution 1 for ALCS.concat_shiftLeft
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:52.169138+00:00
-- url     : https://prove2.me/submissions/8ff89222-8a19-42da-93b5-7185fa5b437e

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_f9.hex_b6.Thm_ALCS_concat_congr
public import Theorems.hex_3e.hex_d7.Thm_ALCS_zeroExt_of_nonneg
public import Theorems.hex_d8.hex_75.Thm_ALCS_shiftLeft_ae

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}
namespace ALCS
theorem _root_.solution (a : ℝ) (ha : 0 ≤ a) (u : Lp U p muPlus) :
    ⇑u =ᵐ[muPlus] concat a ⇑u ⇑(shiftLeft a u) := by
  -- pointwise, `u = u ⋄_a (zeroExt u ∘ (a + ·))`
  have hraw : (⇑u : ℝ → U) = concat a ⇑u (zeroExt ⇑u ∘ fun s => a + s) := by
    funext s
    by_cases hs : s < a
    · simp only [concat, if_pos hs]
    · have hs' : 0 ≤ s := le_trans ha (not_lt.1 hs)
      have e : a + (s - a) = s := by ring
      simp only [concat, if_neg hs, Function.comp_apply, e, zeroExt_of_nonneg (⇑u) hs']
  exact (Filter.EventuallyEq.of_eq hraw).trans
    (concat_congr a (Filter.EventuallyEq.refl _ _) (shiftLeft_ae a u)).symm
end ALCS
