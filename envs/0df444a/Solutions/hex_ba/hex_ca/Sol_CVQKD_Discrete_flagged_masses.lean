-- Prove2me | solution 1 for CVQKD.Discrete.flagged_masses
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:29:57.817423+00:00
-- url     : https://prove2.me/submissions/0d65594c-5f4c-4651-af78-e3b983ca4655

import Definitions.hex_f5.hex_2f.Def_CVQKD_Discrete_Abort_Flagged
import Definitions.hex_04.hex_f9.Def_CVQKD_Discrete_Abort_Refusal
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_7c.hex_c4.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_mass_partition
import Theorems.hex_b6.hex_10.Thm_CVQKD_Security_publicJointIdeal_trace
import Theorems.hex_01.hex_0d.Thm_CVQKD_Security_publicJointIdeal_transcript_trace
import Theorems.hex_21.hex_42.Thm_CVQKD_Security_publicJointState_trace
import Theorems.hex_4c.hex_ab.Thm_CVQKD_Security_publicJoint_transcript_trace
import Theorems.hex_e6.hex_9f.Thm_CVQKD_Security_withAbort_trace

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}
variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
variable {Z A : Type*} [Fintype Z] [Fintype A]
  (B : FiniteClassicalKernel X ((Z × Z) × J)) (L : FiniteClassicalKernel X A)
  (p : F → ℝ) (h : F → Z → Key) (f : X → HermitianTC E) (ν : Measure X)
variable [SeparableSpace E]

theorem solution (hp : ProbabilityWeights p) [Nonempty Key]
    (hBL : ∀ x, (∑ i, B.weight i x) + (∑ a, L.weight a x) = 1)
    (hi : Integrable f ν) (hq : ∀ᵐ x ∂ν, Positive (f x)) :
    realTrace (realOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν ∧
    realTrace (idealOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition B L hBL hi hq
  conv_lhs at hm => lhs; rw [Fintype.sum_prod_type]
  constructor
  · rw [realOutput, withAbort_trace,
      publicJoint_transcript_trace p h (fun ab j => B.mapDensity f ν (ab,j)),
      publicJointState_trace p hp,add_comm]
    simp only [diagonalAssembly_trace]
    exact hm
  · rw [idealOutput, withAbort_trace,
      publicJointIdeal_transcript_trace p h (fun ab j => B.mapDensity f ν (ab,j)),
      publicJointIdeal_trace p hp,add_comm]
    simp only [diagonalAssembly_trace]
    exact hm
