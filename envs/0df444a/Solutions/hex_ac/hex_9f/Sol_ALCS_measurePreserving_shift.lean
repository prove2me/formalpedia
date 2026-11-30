-- Prove2me | solution 1 for ALCS.measurePreserving_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:05.606312+00:00
-- url     : https://prove2.me/submissions/76e970f3-16e8-454d-afa8-4021c912059f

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
    MeasurePreserving (fun s => a + s) muPlus (volume.restrict (Set.Ici a)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Ici : MeasurableSet (Set.Ici a))
  rwa [Set.preimage_const_add_Ici, sub_self] at h
end ALCS
