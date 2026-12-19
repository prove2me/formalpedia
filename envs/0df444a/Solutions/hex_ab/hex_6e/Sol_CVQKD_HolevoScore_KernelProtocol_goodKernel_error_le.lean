-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.goodKernel_error_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:31.557829+00:00
-- url     : https://prove2.me/submissions/028593b1-d21e-4699-8187-31677edacfdd

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_8f.hex_02.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_distance_le

noncomputable section

/-! A single actual trace-nonincreasing classical transition from full XYE
records to private Z and the entire pre-hashing public transcript. The raw
uniform target is private randomness; only F_ver is an independent public seed.
The same kernel is applied to the real density and its full witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory TopologicalSpace CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem solution
    (real witness : (Outcome n × Outcome n) → HermitianTC E)
    (hr : Integrable real (volume.prod volume))
    (hw : Integrable witness (volume.prod volume))
    (hrp : ∀ᵐ p ∂volume.prod volume, Positive (real p))
    (hwp : ∀ᵐ p ∂volume.prod volume, Positive (witness p))
    (δ : ℝ) (hδ : (∫ p, ‖real p - witness p‖ ∂volume.prod volume) ≤ δ) :
    (∑ i, ‖P.goodKernel.mapDensity real (volume.prod volume) i -
      P.goodKernel.mapDensity witness (volume.prod volume) i‖) ≤ δ :=
  (P.goodKernel.mapDensity_distance_le hr hw hrp hwp).trans hδ
