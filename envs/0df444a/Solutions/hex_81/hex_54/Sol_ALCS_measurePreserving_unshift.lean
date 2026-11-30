-- Prove2me | solution 1 for ALCS.measurePreserving_unshift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:40.131131+00:00
-- url     : https://prove2.me/submissions/f3ae8c7c-2d81-4ae4-b02f-ce44c60a1d05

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
namespace ALCS
theorem _root_.solution (a : ℝ) :
    MeasurePreserving (fun s => -a + s) (volume.restrict (Set.Ici a)) muPlus := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) (-a)).restrict_preimage
    (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
  rwa [Set.preimage_const_add_Ici, zero_sub, neg_neg] at h
end ALCS
