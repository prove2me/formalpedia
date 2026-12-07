-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:24:02.69392+00:00
-- url     : https://prove2.me/submissions/b29897e0-0d7c-4901-8f15-23fd0e5eefe9

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10.StageDConditioning

/-- The alive density is measurable on the original probability space,
and the finite-time alive measure integrates it on each natural-past event. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (hX : Kyprianou.Ch10.Levy.HasLevyLaw X)
    (x t : Time) :
    Measurable (levyDensity X x t) ∧
    ∀ A : Set Ω, @MeasurableSet Ω (levyNaturalPast X t) A →
      levyAliveLawAt X x t A = ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ) := by
  have hτ := Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX
  constructor
  · unfold levyDensity
    apply Measurable.ite (measurableSet_lt measurable_const hτ)
    · exact ENNReal.measurable_ofReal.comp ((X.coordinate_measurable t).div_const _)
    · exact measurable_const
  · intro A hA
    have hcoord : Measurable (fun ω : Ω => fun s : {s : Time // s ≤ t} => X.path s.1 ω) :=
      measurable_pi_lambda _ (fun s => X.coordinate_measurable s.1)
    have hc : levyNaturalPast X t ≤ (inferInstance : MeasurableSpace Ω) := hcoord.comap_le
    exact withDensity_apply _ (hc A hA)
