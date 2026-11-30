-- Prove2me | solution 1 for ALCS.exists_concat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:19.144149+00:00
-- url     : https://prove2.me/submissions/8ed5440d-3c50-4f8a-b7d5-6e4c5fa308fc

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
public import Theorems.hex_f1.hex_c1.Thm_ALCS_concat_stronglyMeasurable
public import Theorems.hex_aa.hex_4c.Thm_ALCS_memLp_of_bound
public import Theorems.hex_2a.hex_2f.Thm_ALCS_lp_norm_le
public import Theorems.hex_fe.hex_53.Thm_ALCS_exists_bounded_rep

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
namespace ALCS
theorem _root_.solution (a : ℝ) (u v : Lp U ∞ muPlus) {C : ℝ}
    (hC : 0 ≤ C) (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) :
    ∃ w : Lp U ∞ muPlus, ‖w‖ ≤ C ∧ ⇑w =ᵐ[muPlus] concat a ⇑u ⇑v := by
  obtain ⟨f, hf, hfb, huf⟩ := exists_bounded_rep u hC hu
  obtain ⟨g, hg, hgb, hvg⟩ := exists_bounded_rep v hC hv
  have hb : ∀ t, ‖concat a f g t‖ ≤ C := by
    intro t
    by_cases ht : t < a
    · simpa [concat, ht] using hfb t
    · simpa [concat, ht] using hgb (t - a)
  have hm := memLp_of_bound (concat_stronglyMeasurable hf hg a) hb
  refine ⟨hm.toLp _, ?_, ?_⟩
  · apply lp_norm_le hC
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [ht]
    exact hb t
  · exact hm.coeFn_toLp.trans (concat_congr a huf hvg).symm
end ALCS
