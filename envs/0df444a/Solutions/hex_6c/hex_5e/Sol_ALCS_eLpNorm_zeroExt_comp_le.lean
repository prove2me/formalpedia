-- Prove2me | solution 1 for ALCS.eLpNorm_zeroExt_comp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:24.44076+00:00
-- url     : https://prove2.me/submissions/689aaee9-8755-407a-b6cc-6d3c0ffce9bc

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_10.hex_bc.Thm_ALCS_eLpNorm_zeroExt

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
theorem _root_.solution (u : Lp U p muPlus) {φ : ℝ → ℝ}
    (hφ : MeasurePreserving φ volume volume) :
    eLpNorm (zeroExt ⇑u ∘ φ) p muPlus ≤ eLpNorm (⇑u) p muPlus :=
  calc eLpNorm (zeroExt ⇑u ∘ φ) p muPlus
      ≤ eLpNorm (zeroExt ⇑u ∘ φ) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (zeroExt ⇑u) p volume :=
        eLpNorm_comp_measurePreserving (memLp_zeroExt u).aestronglyMeasurable hφ
    _ = eLpNorm (⇑u) p muPlus := eLpNorm_zeroExt u
end ALCS
