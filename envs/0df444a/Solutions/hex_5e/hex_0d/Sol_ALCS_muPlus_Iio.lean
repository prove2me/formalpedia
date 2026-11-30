-- Prove2me | solution 1 for ALCS.muPlus_Iio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:45.93713+00:00
-- url     : https://prove2.me/submissions/042ccc93-1044-4a5a-887a-ed3f5d3a1e13

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp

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
theorem _root_.solution (τ : ℝ) : muPlus (Set.Iio τ) = ENNReal.ofReal τ := by
  rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ici_inter_Iio,
    Real.volume_Ico, sub_zero]
end ALCS
