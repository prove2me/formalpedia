-- Prove2me | solution 1 for CVQKD.Discrete.accepted_exact
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:48:01.755046+00:00
-- url     : https://prove2.me/submissions/79df76f3-f553-4b0c-afdb-33f3052a8c2b

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_fb.hex_33.Def_CVQKD_Discrete_Protocol_Attack
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_06.hex_5e.Thm_CVQKD_Discrete_sample_state_preparation

noncomputable section

section
/-! Literal counting on discrete words and volume on Bob's complex record. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.TraceClass.HermitianTC CVQKD.Energy TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (C : Constellation m) (N : BlockChannel n E)

private theorem prepareMeasure_exact (K : Mixing m) (r : Words n m) (y : Outcome n) :
    toTC (prepareMeasure C N r y) = (Real.pi ^ n)⁻¹ •
      sampleState (samplingMap C K) (attacked C K N) r y := by
  rw [sample_state_preparation, prepareMeasure, map_smul, map_smul]
  rfl
end CVQKD.Discrete
end

/-! Literal counting on discrete words and volume on Bob's complex record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.TraceClass.HermitianTC CVQKD.Energy TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (C : Constellation m) (N : BlockChannel n E)
set_option synthInstance.maxHeartbeats 150000

theorem solution {l : ℕ} (T : ScoreTest n m l) (K : Mixing m)
    (r : Words n m) (y : Outcome n) :
    toTC ((T.accepted r).indicator (prepareMeasure C N r) y) = (Real.pi ^ n)⁻¹ •
      (T.accepted r).indicator (sampleState (samplingMap C K) (attacked C K N) r) y := by
  by_cases hy : y ∈ T.accepted r
  · simpa only [Set.indicator_of_mem hy] using prepareMeasure_exact C N K r y
  · simp [Set.indicator_of_notMem hy]
