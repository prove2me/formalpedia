-- Prove2me | solution 1 for Kyprianou.Ch02.levyBoundedVariationNecessityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T20:39:00.651493+00:00
-- url     : https://prove2.me/submissions/a999bf9a-10b3-46ca-b560-f52a7714ae37

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_e5.hex_78.Thm_Kyprianou_Ch02_levyBVForcesZeroGaussianV1
import Theorems.hex_6f.hex_36.Thm_Kyprianou_Ch02_levyBVForcesFirstJumpMomentV1
open MeasureTheory ProbabilityTheory Complex Kyprianou
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (a : ℝ) (σ : ℝ≥0) (levyMeasure : Measure ℝ)
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨-a, σ ^ 2, levyMeasure, hlevyMeasure⟩ ξ)) :
    (∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t : ℝ≥0 => X t ω) Set.univ) →
    (σ = 0 ∧ Integrable (fun x : ℝ => min (1 : ℝ) |x|) levyMeasure) := by
  intro hBV
  constructor
  · exact Kyprianou.Ch02.levyBVForcesZeroGaussianV1
      a σ levyMeasure hlevyMeasure P X hX hchar hBV
  · exact Kyprianou.Ch02.levyBVForcesFirstJumpMomentV1
      a σ levyMeasure hlevyMeasure P X hX hchar hBV
