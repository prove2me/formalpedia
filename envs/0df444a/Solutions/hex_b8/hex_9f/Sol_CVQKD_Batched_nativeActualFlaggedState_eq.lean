-- Prove2me | solution 1 for CVQKD.Batched.nativeActualFlaggedState_eq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:49.643843+00:00
-- url     : https://prove2.me/submissions/a0e244b9-bbdf-4cea-badc-602d429f5a59

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_85.hex_2c.Thm_CVQKD_SecondSimplification_nativeKernel_output_direct

noncomputable section

/-! Both keys and all abort transcripts in native preparation coordinates.
The direct source transport is applied block by block to the exact v0.25 batched score-test
kernels; it does not assume an output equivalence with a rectangle protocol. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Channels CVQKD.SecondSimplification CVQKD.Parallel.SourceReplacement CVQKD.Parallel.Reconciliation CVQKD.Security
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]
omit [SeparableSpace E]

theorem solution (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeActualFlaggedState P sourceParameter N p hash =
      actualFlaggedKeyState P p hash (mixedPMDensity n sourceParameter N) := by
  simp only [nativeActualFlaggedState, nativeKernel_output_direct,
    actualFlaggedKeyState]
  rfl
