-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.actualOutputMismatchMass_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:47.060867+00:00
-- url     : https://prove2.me/submissions/a0642dbe-8aa3-453b-954e-d62698440a27

import Definitions.hex_c5.hex_fe.Def_CVQKD_HolevoScore_Kernel_Abort
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_84.hex_4a.Thm_CVQKD_HolevoScore_KernelProtocol_actual_final_mismatch_mass_le
import Theorems.hex_8d.hex_01.Thm_CVQKD_Security_publicJoint_transcript_mismatch

noncomputable section

section
/-! Literal finite classical outputs under the stipulated ideal authenticated
delivery of the protocol messages. The accept flag and absent keys are explicit;
the ideal retains the exact stage-specific abort transcript and Eve blocks.
This is an output-state model, not an arbitrary interactive-resource theorem. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

omit [SeparableSpace E] in
private theorem actualOutputMismatchMass_eq (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    P.actualOutputMismatchMass p hash w = publicMismatchMass p hash (P.decodedBlocks w) := by
  exact publicJoint_transcript_mismatch p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))
end CVQKD.HolevoScore.KernelProtocol
end

/-! Literal finite classical outputs under the stipulated ideal authenticated
delivery of the protocol messages. The accept flag and absent keys are explicit;
the ideal retains the exact stage-specific abort transcript and Eve blocks.
This is an output-state model, not an arbitrary interactive-resource theorem. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    P.actualOutputMismatchMass p hash w ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [P.actualOutputMismatchMass_eq]
  exact P.actual_final_mismatch_mass_le p hp hash hi hwp hm
