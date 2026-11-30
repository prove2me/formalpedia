-- Prove2me | solution 1 for Kyprianou.Ch01.reverseLampertiAtZeroEqualsInitialAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T14:22:12.057858+00:00
-- url     : https://prove2.me/submissions/bfa248c7-93d1-43d8-8a88-6f044d3a83ea

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_89.hex_e2.Thm_Kyprianou_Ch01_integerCompoundPoissonRightContinuousAE
import Theorems.hex_41.hex_d4.Thm_Kyprianou_Ch01_reverseCompoundPoissonIntegerStartsAtInitialStateAE
import Theorems.hex_87.hex_b1.Thm_Kyprianou_Ch01_reverseLampertiZeroTimePathwiseOfContinuousAtZero
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (rate : ℝ≥0) (hrate : 0 < rate)
    (arrival marks : ℕ → Ω → ℝ)
    (jumpLaw : Measure ℝ) [IsProbabilityMeasure jumpLaw]
    (hdriver : IsCompoundPoissonDriver arrival marks rate jumpLaw Q) :
    ∀ y : ℕ, ∀ᵐ ω ∂Q,
      (compoundPoissonToBranching
        (integerCompoundPoisson y arrival marks) 0 ω).toNat = y := by
  intro y
  have hRC :=
    Kyprianou.Ch01.integerCompoundPoissonRightContinuousAE
      Q rate hrate arrival marks jumpLaw hdriver y
  have hStart :=
    Kyprianou.Ch01.reverseCompoundPoissonIntegerStartsAtInitialStateAE
      Q rate hrate arrival marks jumpLaw hdriver y
  filter_upwards [hRC, hStart] with ω hrc h0
  have hn : 0 ≤ integerCompoundPoisson y arrival marks 0 ω := by
    rw [h0]
    exact Int.natCast_nonneg y
  have hRecover :=
    Kyprianou.Ch01.reverseLampertiZeroTimePathwiseOfContinuousAtZero
      (integerCompoundPoisson y arrival marks) ω hn (hrc 0)
  simpa [h0] using hRecover
