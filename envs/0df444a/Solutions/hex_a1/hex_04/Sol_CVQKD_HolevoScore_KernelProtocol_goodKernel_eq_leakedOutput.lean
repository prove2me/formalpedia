-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.goodKernel_eq_leakedOutput
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:21.700602+00:00
-- url     : https://prove2.me/submissions/5be7e9e5-1f89-44ac-a203-fc9b02c17e47

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_34.hex_7f.Thm_CVQKD_HolevoScore_KernelProtocol_goodKernel_weight
import Theorems.hex_59.hex_3f.Thm_CVQKD_Parallel_Reconciliation_softDensity_integrable
import Theorems.hex_a2.hex_e0.Thm_CVQKD_Parallel_Reconciliation_softDensity_positive

noncomputable section

/-! The actual good accepted pre-hashing witness: one full-record kernel is
used for the real state and witness, while its operator bound follows from the
literal soft reference law and finite syndrome/tag leakage. No hashing theorem
or secrecy-distance composition is included. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
  {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (z : RawTargets n) (c : Announcement n q) (f : F) (msg : P.LeakedMessage) :
    P.goodKernel.mapDensity w (recordMeasure n) (z,c,f,msg) =
      leakedOutput P.seedProbability P.goodSelection
        (softDensity n P.divisible q w) (recordMeasure n) z c f msg := by
  have hi := selectedDensity_integrable (P.goodSelection_measurable z c f msg).aestronglyMeasurable
    (Eventually.of_forall (P.goodSelection_nonneg z c f msg))
    (Eventually.of_forall (P.goodSelection_le_one z c f msg))
    (softDensity_integrable n P.divisible q hwi z c)
  have hp := selectedDensity_positive
    (Eventually.of_forall (P.goodSelection_nonneg z c f msg))
    (softDensity_positive n P.divisible q hwp z c)
  change densityIntegral (selectedDensity (P.goodKernel.weight (z,c,f,msg)) w) (recordMeasure n) =
    P.seedProbability f • densityIntegral
      (selectedDensity (P.goodSelection z c f msg) (softDensity n P.divisible q w z c))
      (recordMeasure n)
  rw [← densityIntegral_smul hi hp (P.seed_nonneg f)]
  apply densityIntegral_congr_ae
  apply Eventually.of_forall
  intro xy
  rcases msg with ⟨s,t,u,v⟩
  change P.goodKernel.weight (z,c,f,s,t,u,v) xy • w xy = _
  rw [show P.goodKernel.weight (z,c,f,s,t,u,v) xy = _ from
    P.goodKernel_weight z c f s t u v xy]
  by_cases hg : P.goodAccepted z xy <;>
    by_cases hc : announce n P.divisible q z xy.2 = c <;>
    by_cases hs : P.syndrome z = s <;>
    by_cases ht : P.verification f z = t <;>
    simp [selectedDensity, goodSelection, softDensity, hg, hc, hs, ht, smul_smul, mul_comm]
