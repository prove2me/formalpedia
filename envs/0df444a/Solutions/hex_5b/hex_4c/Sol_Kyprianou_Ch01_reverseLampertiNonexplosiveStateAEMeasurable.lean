-- Prove2me | solution 1 for Kyprianou.Ch01.reverseLampertiNonexplosiveStateAEMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T21:01:21.528672+00:00
-- url     : https://prove2.me/submissions/88a676ef-2e00-4cbe-b2fb-419d9a1f06f6

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_fc.hex_1e.Thm_Kyprianou_Ch01_measurableWithTopIntegerRandomTimeEvaluation
import Theorems.hex_4c.hex_40.Thm_Kyprianou_Ch01_reverseLampertiNonexplosiveJointClockVersion
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
/-- A jointly measurable integer-process version and globally measurable
inverse clock supply a.e.-measurable exact reverse Lamperti states. -/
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
    (∀ (y : ℕ) (t : ℝ≥0),
      AEMeasurable
        (fun ω : Ω => (compoundPoissonToBranching
          (integerCompoundPoisson y arrival marks) t ω).toNat) Q) := by
  intro y t
  obtain ⟨W, T, hJoint, hT, hEq⟩ :=
    Kyprianou.Ch01.reverseLampertiNonexplosiveJointClockVersion
      Q rate hrate offspring hNoZeroJumps
      arrival marks jumpLaw hdriver hSupport hJumpMass hNoExplosion y
  have hEval : Measurable (fun ω : Ω =>
      (if T t ω = ⊤ then (0 : ℤ)
       else W ((T t ω).untopD 0) ω).toNat) :=
    Kyprianou.Ch01.measurableWithTopIntegerRandomTimeEvaluation
      W hJoint (T t) (hT t)
  apply hEval.aemeasurable.congr
  filter_upwards [hEq] with ω hω
  exact (hω t).symm
