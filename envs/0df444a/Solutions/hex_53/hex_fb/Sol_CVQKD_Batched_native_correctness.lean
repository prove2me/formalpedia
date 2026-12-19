-- Prove2me | solution 1 for CVQKD.Batched.native_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:53.842659+00:00
-- url     : https://prove2.me/submissions/0272e710-d735-4f5f-b33e-fc90b23d59c4

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_0e.hex_6b.Thm_CVQKD_Batched_actualOutputMismatchMass_le
import Theorems.hex_b8.hex_9f.Thm_CVQKD_Batched_nativeActualFlaggedState_eq
import Theorems.hex_44.hex_9c.Thm_CVQKD_Channels_mixedPMDensity_positive
import Theorems.hex_d8.hex_0f.Thm_CVQKD_SecondSimplification_mixedPMDensity_integrable_traceLimit
import Theorems.hex_14.hex_3d.Thm_CVQKD_SecondSimplification_mixedPMDensity_trace_traceLimit

noncomputable section

/-! Positivity, input-trace preservation, native normalisation and correctness
for the complete v0.25 output. No accepted output is normalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.SecondSimplification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security CVQKD.Purification CVQKD.Fock CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]
omit [Nonempty K]

theorem solution (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    outputMismatchMass P (nativeActualFlaggedState P sourceParameter N p hash) ≤
      (2 : ℝ)^(-(r : ℤ)) := by
  rw [nativeActualFlaggedState_eq, outputMismatchMass_actual]
  apply actualOutputMismatchMass_le P p hp hash
    (mixedPMDensity_integrable_traceLimit n sourceParameter N)
    (Eventually.of_forall (mixedPMDensity_positive n sourceParameter N))
  exact (mixedPMDensity_trace_traceLimit n sourceParameter N).le
