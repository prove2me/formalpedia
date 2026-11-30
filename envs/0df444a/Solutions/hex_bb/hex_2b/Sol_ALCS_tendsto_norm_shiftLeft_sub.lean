-- Prove2me | solution 1 for ALCS.tendsto_norm_shiftLeft_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:04.777135+00:00
-- url     : https://prove2.me/submissions/79006721-923e-45b7-8b0b-233d25da5696

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_67.hex_d4.Thm_ALCS_norm_shiftLeft_sub_le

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
theorem _root_.solution [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Lp U p muPlus) :
    Tendsto (fun a => ‖shiftLeft a u - u‖) (𝓝 0) (𝓝 0) := by
  -- continuity of translations in `L^p(ℝ)` (Mathlib)
  have hlim : Tendsto (fun a => translateLp u a) (𝓝 0) (𝓝 (translateLp u 0)) := by
    unfold translateLp
    exact Filter.Tendsto.compMeasurePreservingLp tendsto_const_nhds
      (translation.continuous.tendsto 0) measurePreserving_translation
      (measurePreserving_translation 0) hp
  exact squeeze_zero (fun a => norm_nonneg _) (fun a => norm_shiftLeft_sub_le a u)
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
end ALCS
