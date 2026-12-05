-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSingularSupremumPotentialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:00:39.425684+00:00
-- url     : https://prove2.me/submissions/75608ae3-2131-4217-a1a9-d8b1c84d9c7e

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_a6.hex_15.Thm_Kyprianou_Ch08_StageB_sourceSupremumPotentialRightScaleDerivativeV1
import Theorems.hex_12.hex_40.Thm_Kyprianou_Ch08_StageB_sourceFlatZeroScaleForcesCommonLowerBoundV1
import Theorems.hex_a4.hex_c4.Thm_Kyprianou_Ch08_StageB_levyLowerBoundForcesNonnegativeMarginalsV1
import Theorems.hex_f9.hex_81.Thm_Kyprianou_Ch08_StageB_levyNonnegativeMarginalsGiveMonotonePathsV1
import Theorems.hex_e2.hex_9d.Thm_Kyprianou_Ch08_StageB_monotoneLevySupremumOccupationAtZeroV1
import Theorems.hex_3e.hex_88.Thm_Kyprianou_Ch08_StageB_occupationDiscountSupTendsToZeroV1
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (x a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a)
    (hzero : derivWithin (W 0) (Ici a) a = 0)
    (hpos : ∀ r : ℝ, 0 < r →
      IsSupremumReflectedPotential P D.X r x a (supremumReflectedScaleResolvent W r x a)) :
    ∃ U : Measure ℝ, IsSupremumReflectedPotential P D.X 0 x a U ∧ U {0} = ⊤ ∧
      ∀ B : Set ℝ, MeasurableSet B →
        U B = ⨆ n : ℕ, (supremumReflectedScaleResolvent W (1 / (((n+1 : ℕ) : ℝ))) x a) B := by
  have hScale := (sourceSupremumPotentialRightScaleDerivativeV1 Ω P D ψ W hψ hW 0 a le_rfl ha).2.2.2.2 hzero
  let b := a+1
  have hab : a < b := lt_add_of_pos_right _ zero_lt_one
  have hbound := sourceFlatZeroScaleForcesCommonLowerBoundV1 Ω P D ψ W hψ hW b
    (ha.trans hab) (fun c hc => hScale.2.2 b c hab hc)
  have hMarginal := levyLowerBoundForcesNonnegativeMarginalsV1 P D.X D.levy (-b)
    (fun t => hbound.mono (fun _ h => h t))
  have hm := levyNonnegativeMarginalsGiveMonotonePathsV1 P D.X D.levy hMarginal
  have hLap := (sourceUpperPassageTransformV1 Ω P D ψ hψ).2 0 le_rfl x hx
  rw [hScale.2.1,neg_zero,zero_mul,Real.exp_zero] at hLap
  obtain ⟨U,hU,hU0,hMeas⟩ := monotoneLevySupremumOccupationAtZeroV1 P D.X D.levy
    hm x a hx ha hxa hLap
  refine ⟨U,hU,hU0,?_⟩
  intro B hB
  let f (t : ℝ≥0) := P {ω | (t : WithTop ℝ≥0) < reflectedSupExit D.X x a ω ∧
    reflectAtSup D.X x t ω ∈ B}
  have hu := hU.2.2.2.2 B hB
  simp only [zero_mul,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] at hu
  rw [hu,occupationDiscountSupTendsToZeroV1 positiveTimeLebesgue
    (fun t : ℝ≥0 => (t : ℝ)) measurable_coe_nnreal_real (fun t => t.2) f (hMeas B hB)]
  congr 1
  funext n
  symm
  exact (hpos _ (by positivity)).2.2.2.2 B hB
