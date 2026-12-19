-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.actual_final_mismatch_mass_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:14.521162+00:00
-- url     : https://prove2.me/submissions/b3308216-f4e1-4c6d-9f5a-301fd2998171

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_8e.hex_50.Thm_CVQKD_HolevoScore_KernelProtocol_actual_incorrectAccepted_mass_le
import Theorems.hex_f4.hex_d5.Thm_CVQKD_HolevoScore_KernelProtocol_decodedBlocks_mismatchMass
import Theorems.hex_3a.hex_bf.Thm_CVQKD_Security_publicMismatchMass_le

noncomputable section

/-! The actual decoded raw string is retained before hashing. Every marginal
and mismatch identity is derived from the existing accepted/bad kernels. -/
set_option backward.isDefEq.respectTransparency false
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
variable {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    publicMismatchMass p hash (P.decodedBlocks w) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  have h := publicMismatchMass_le p hp hash (P.decodedBlocks w) (P.decodedBlocks_positive hi hwp)
  rw [P.decodedBlocks_mismatchMass hi hwp] at h
  exact h.trans (P.actual_incorrectAccepted_mass_le hi hwp hm)
