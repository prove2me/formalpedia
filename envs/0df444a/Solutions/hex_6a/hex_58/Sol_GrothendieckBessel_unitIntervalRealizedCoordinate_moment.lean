-- Prove2me | solution 1 for GrothendieckBessel.unitIntervalRealizedCoordinate_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:23:47.810303+00:00
-- url     : https://prove2.me/submissions/66113be9-a44d-47bf-98c5-78f64c04a802

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Theorems.hex_e6.hex_d8.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_apply
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    {ν : ProbabilityMeasure (ClosedComplexUnitDiskProduct J)}
    {g : I → ClosedComplexUnitDiskProduct J}
    (hg_meas : Measurable g)
    (hg_map : Measure.map g volume =
      (ν : Measure (ClosedComplexUnitDiskProduct J)))
    (j k : J) :
    l2InnerOn unitInterval (unitIntervalRealizedCoordinate g j)
        (unitIntervalRealizedCoordinate g k) =
      ∫ x, diskMomentBCF j k x
        ∂(ν : Measure (ClosedComplexUnitDiskProduct J)) := by
  have hcoe := unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe
    (fun t : ℝ => unitIntervalRealizedCoordinate g j t *
      star (unitIntervalRealizedCoordinate g k t))
  unfold l2InnerOn
  change ∫ t : ℝ, unitIntervalRealizedCoordinate g j t *
      star (unitIntervalRealizedCoordinate g k t) ∂μOn unitInterval =
    ∫ x, diskMomentBCF j k x ∂(ν : Measure (ClosedComplexUnitDiskProduct J))
  rw [μOn]
  change ∫ t : ℝ, unitIntervalRealizedCoordinate g j t *
      star (unitIntervalRealizedCoordinate g k t) ∂volume.restrict unitInterval =
    ∫ x, diskMomentBCF j k x ∂(ν : Measure (ClosedComplexUnitDiskProduct J))
  have hcoe_unit :
      ∫ x : I, unitIntervalRealizedCoordinate g j (x : ℝ) *
          star (unitIntervalRealizedCoordinate g k (x : ℝ)) ∂volume =
        ∫ t : ℝ, unitIntervalRealizedCoordinate g j t *
          star (unitIntervalRealizedCoordinate g k t) ∂volume.restrict unitInterval := by
    simpa [unitInterval] using hcoe
  rw [← hcoe_unit]
  rw [← hg_map]
  rw [MeasureTheory.integral_map hg_meas.aemeasurable
    (by exact (diskMomentBCF j k).continuous.measurable.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with x
  simp [diskMomentBCF, unitIntervalRealizedCoordinate_apply]
end GrothendieckBessel
