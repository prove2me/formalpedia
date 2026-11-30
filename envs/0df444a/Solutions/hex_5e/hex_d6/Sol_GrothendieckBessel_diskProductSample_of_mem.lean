-- Prove2me | solution 1 for GrothendieckBessel.diskProductSample_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:19:26.139371+00:00
-- url     : https://prove2.me/submissions/c6e0fad1-50df-4e04-b762-251b0b00781d

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [DecidableEq J]
    {T : Finset J}
    {a : {j // j ∈ T} → ℝ → ℂ}
    {ha_bound : ∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1}
    {j : J} (hj : j ∈ T) {t : ℝ} (ht : t ∈ unitInterval) :
    ((diskProductSample T a ha_bound t j : ClosedComplexUnitDisk) : ℂ) =
      a ⟨j, hj⟩ t := by
  classical
  simp [diskProductSample, hj, ht, Complex.toClosedUnitDisk]
end GrothendieckBessel
