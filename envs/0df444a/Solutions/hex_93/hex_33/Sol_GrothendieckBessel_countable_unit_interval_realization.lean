-- Prove2me | solution 1 for GrothendieckBessel.countable_unit_interval_realization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:50:23.242799+00:00
-- url     : https://prove2.me/submissions/bc38cbb2-ec66-4962-85a1-8be1a53dde20

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Theorems.hex_e9.hex_c0.Thm_GrothendieckBessel_realization_on_unit_interval
import Theorems.hex_15.hex_dd.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_aestronglyMeasurable
import Theorems.hex_1b.hex_12.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_bound
import Theorems.hex_6a.hex_58.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_moment
import Theorems.hex_c2.hex_ad.Thm_GrothendieckBessel_countable_moment_measure


set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    (h : J → J → ℂ)
    (hh : FiniteHermitianPositiveContraction h) :
    ∃ f : J → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (f j) (μOn unitInterval)) ∧
        (∀ j t, t ∈ unitInterval → ‖f j t‖ ≤ 1) ∧
          (∀ j k, l2InnerOn unitInterval (f j) (f k) = h j k) := by
  rcases countable_moment_measure h hh with ⟨ν, hν⟩
  rcases realization_on_unit_interval
      (ClosedComplexUnitDiskProduct J)
      (by infer_instance)
      (ν : Measure (ClosedComplexUnitDiskProduct J)) with
    ⟨g, hg_meas, hg_map⟩
  refine ⟨fun j => unitIntervalRealizedCoordinate g j, ?_, ?_, ?_⟩
  · intro j
    exact unitIntervalRealizedCoordinate_aestronglyMeasurable hg_meas j
  · intro j t ht
    exact unitIntervalRealizedCoordinate_bound g j ht
  · intro j k
    rw [unitIntervalRealizedCoordinate_moment hg_meas hg_map j k]
    exact hν j k
end GrothendieckBessel
