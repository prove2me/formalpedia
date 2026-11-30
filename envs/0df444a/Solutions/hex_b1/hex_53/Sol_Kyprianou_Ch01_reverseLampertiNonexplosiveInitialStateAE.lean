-- Prove2me | solution 1 for Kyprianou.Ch01.reverseLampertiNonexplosiveInitialStateAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T22:41:44.539207+00:00
-- url     : https://prove2.me/submissions/37353768-9ba3-4276-9bf4-c0f0bd8135bc

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_41.hex_d4.Thm_Kyprianou_Ch01_reverseCompoundPoissonIntegerStartsAtInitialStateAE
import Theorems.hex_89.hex_e2.Thm_Kyprianou_Ch01_integerCompoundPoissonRightContinuousAE
import Theorems.hex_87.hex_b1.Thm_Kyprianou_Ch01_reverseLampertiZeroTimePathwiseOfContinuousAtZero
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (rate : ℝ≥0) (hrate : 0 < rate)
    (offspring : PMF ℕ) (hNoZeroJumps : offspring 1 = 0)
    (arrival marks : ℕ → Ω → ℝ)
    (jumpLaw : Measure ℝ) [IsProbabilityMeasure jumpLaw]
    (hdriver : IsCompoundPoissonDriver arrival marks rate jumpLaw Q)
    (hSupport : jumpLaw
      {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1)
    (hJumpMass : ∀ k : ℕ,
      jumpLaw ({((k : ℝ) - 1)} : Set ℝ) = offspring k)
    (hNoExplosion : ∀ y : ℕ, ∀ᵐ ω ∂Q,
      ∀ t : ℝ≥0, ∃ s : ℝ≥0,
        (t : ℝ≥0∞) <
          reciprocalOccupation (integerCompoundPoisson y arrival marks) s ω) :
    ∀ y : ℕ, ∀ᵐ ω ∂Q,
      (compoundPoissonToBranching
        (integerCompoundPoisson y arrival marks) 0 ω).toNat = y := by
  intro y
  have hStart :=
    Kyprianou.Ch01.reverseCompoundPoissonIntegerStartsAtInitialStateAE
      Q rate hrate arrival marks jumpLaw hdriver y
  have hRight :=
    Kyprianou.Ch01.integerCompoundPoissonRightContinuousAE
      Q rate hrate arrival marks jumpLaw hdriver y
  filter_upwards [hStart, hRight] with ω hInitial hContinuous
  have hNonneg : 0 ≤ integerCompoundPoisson y arrival marks 0 ω := by
    simp [hInitial]
  have hZero :=
    Kyprianou.Ch01.reverseLampertiZeroTimePathwiseOfContinuousAtZero
      (integerCompoundPoisson y arrival marks) ω hNonneg (hContinuous 0)
  simpa [hInitial] using hZero
