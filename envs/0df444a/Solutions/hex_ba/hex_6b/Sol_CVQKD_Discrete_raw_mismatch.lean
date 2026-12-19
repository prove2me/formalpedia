-- Prove2me | solution 1 for CVQKD.Discrete.raw_mismatch
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:06:43.30982+00:00
-- url     : https://prove2.me/submissions/478aed3d-7e75-4366-bda5-9fb645ce3278

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_2d.hex_79.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_weighted_mapDensity_trace

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {X J Z V Tag : Type*} [MeasurableSpace X] [Fintype J] [Fintype Z]
  [Fintype V] [Fintype Tag] [DecidableEq Tag]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] {μ : Measure X} (R : FiniteClassicalKernel X ((Z × Z) × J))
variable [DecidableEq Z]

theorem solution {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1)
    {d : ℝ} (hd : 0 ≤ d) (he : ∀ x, ∑ i, errorWeight i * R.weight i x ≤ d) :
    mismatchMass (rawPair R μ f) ≤ d := by
  have hw : mismatchMass (rawPair R μ f) =
      ∑ i, errorWeight i * realTrace (R.mapDensity f μ i) := by
    unfold mismatchMass
    rw [Finset.sum_comm]
    simp only [rawPair, diagonalAssembly_trace, Fintype.sum_prod_type, errorWeight]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a = b <;> simp [h]
  rw [hw,R.weighted_mapDensity_trace errorWeight hf hp]
  refine le_trans ?_ (mul_le_of_le_one_right hd hm)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((traceCLM.integrable_comp hf).const_mul d) ?_
  · filter_upwards [hp] with x hx
    apply mul_nonneg _ hx.trace_nonneg
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by unfold errorWeight; split <;> norm_num) (R.nonneg _ _)
  · filter_upwards [hp] with x hx
    exact mul_le_mul_of_nonneg_right (he x) hx.trace_nonneg
