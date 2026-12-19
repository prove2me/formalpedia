-- Prove2me | solution 1 for CVQKD.Batched.fullRecord_joint_key_abort_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:13.366619+00:00
-- url     : https://prove2.me/submissions/5e9f113d-3db3-45bf-8a67-2639e57c6790

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_c5.hex_fe.Def_CVQKD_HolevoScore_Kernel_Abort
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_ae.hex_b7.Def_CVQKD_V035Parallel_Classical_Extraction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_6e.hex_be.Thm_CVQKD_Batched_complete_distance_transfer
import Theorems.hex_7a.hex_22.Thm_CVQKD_HolevoScore_KernelProtocol_actualAccepted_distance_eq_joint
import Theorems.hex_8e.hex_50.Thm_CVQKD_HolevoScore_KernelProtocol_actual_incorrectAccepted_mass_le
import Theorems.hex_d6.hex_0d.Thm_CVQKD_HolevoScore_KernelProtocol_decodedBlocks_diagonal
import Theorems.hex_f4.hex_d5.Thm_CVQKD_HolevoScore_KernelProtocol_decodedBlocks_mismatchMass
import Theorems.hex_36.hex_25.Thm_CVQKD_HolevoScore_KernelProtocol_fullWitness_prehash_subnormal
import Theorems.hex_14.hex_d7.Thm_CVQKD_HolevoScore_KernelProtocol_goodKernel_virtual_indicator_eq
import Theorems.hex_3a.hex_04.Thm_CVQKD_Security_assembly_smul
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub
import Theorems.hex_77.hex_50.Thm_CVQKD_V035Parallel_Classical_joint_extraction

noncomputable section

section
/-! The contributed classical extraction theorem applied to the existing
batched protocol. The same full-record witness supplies both approximation
and domination. Verification, good-map contraction and the m+r leakage
allowance are derived here; no second protocol or output state is introduced.
The complete actual abort output and actual retained marginal are preserved. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace

namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

/-- Removing exactly the matching diagonal of a positive pair state costs
its actual mismatch mass in unhalved block norm. -/
private theorem blockNorm_sub_copyKey_diagonal {Z E : Type*} [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Z × Z → HermitianTC E) (hρ : ∀ ab, Positive (ρ ab)) :
    blockNorm (fun ab => ρ ab - copyKey (fun z => ρ (z,z)) ab) = mismatchMass ρ := by
  unfold blockNorm mismatchMass
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : a = b
  · subst a
    simp only [copyKey, ite_true, sub_self, norm_zero]
  · simp only [copyKey, hab, ite_false, sub_zero]
    exact (hρ (a,b)).traceNorm_eq

end CVQKD.Security

namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction CVQKD.SecondSimplification CVQKD.Security CVQKD.Integration

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]
end CVQKD.Batched
end

/-! The contributed classical extraction theorem applied to the existing
batched protocol. The same full-record witness supplies both approximation
and domination. Verification, good-map contraction and the m+r leakage
allowance are derived here; no second protocol or output state is introduced.
The complete actual abort output and actual retained marginal are preserved. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction CVQKD.SecondSimplification CVQKD.Security CVQKD.Integration
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem solution
    {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hrm : (∫ xy, realTrace (real xy) ∂recordMeasure n) ≤ 1)
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (A d : ℝ) (hA : 0 ≤ A)
    (herr : (∫ xy, ‖P.test.event.indicator real xy - witness xy‖
      ∂recordMeasure n) ≤ d)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) :
    (1 / 2 : ℝ) * ‖actualFlaggedKeyState P p hash real -
      idealFlaggedKeyState P p hash real‖ ≤ d + (2 : ℝ) ^ (-(r : ℤ)) +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * P.prehashCoefficient A) := by
  have hri := hr.indicator P.test.measurable_event
  have hrpi : ∀ᵐ xy ∂recordMeasure n, Positive (P.test.event.indicator real xy) := by
    filter_upwards [hrp] with xy hxy
    by_cases ha : xy ∈ P.test.event
    · simpa only [Set.indicator_of_mem ha] using hxy
    · simp only [Set.indicator_of_notMem ha]
      exact positive_zero
  obtain ⟨hsp, hst, hWp, hWm, hWd, hd⟩ := P.fullWitness_prehash_subnormal
    hs hs0 hσ hσ0 hσ1 (P.test.event.indicator real) witness
    hri hw hrpi hwp hwm A d herr hdom
  have hsame : P.goodKernel.mapDensity (P.test.event.indicator real) (recordMeasure n) =
      P.goodKernel.mapDensity real (recordMeasure n) := P.goodKernel_virtual_indicator_eq real
  rw [hsame] at hd
  let good := fun z => diagonalAssembly (fun Q =>
    P.goodKernel.mapDensity real (recordMeasure n) (z,Q))
  let W := fun z => diagonalAssembly (fun Q =>
    P.goodKernel.mapDensity witness (recordMeasure n) (z,Q))
  let ref := diagonalAssembly (P.prehashReference s σ μ)
  have hadom (z : RawTargets n) : Positive (P.prehashCoefficient A • ref - W z) := by
    have he : diagonalAssembly (fun Q => P.prehashCoefficient A •
        P.prehashReference s σ μ Q - P.goodKernel.mapDensity witness (recordMeasure n) (z,Q)) =
        P.prehashCoefficient A • ref - W z := by
      rw [diagonalAssembly_sub, assembly_smul]
    rw [← he]
    apply diagonalAssembly_positive
    intro Q
    apply (operator_le_iff_positive_sub _ _).mp
    simpa only [map_smul] using hWd z Q
  have hdist : blockNorm (fun z => good z - W z) ≤ d := by
    simpa only [good, W, blockNorm, ← diagonalAssembly_sub, diagonalAssembly_norm,
      Fintype.sum_prod_type] using hd
  have hbad : blockNorm (fun ab => P.decodedBlocks real ab - copyKey good ab) ≤
      (2 : ℝ) ^ (-(r : ℤ)) := by
    have he := blockNorm_sub_copyKey_diagonal (P.decodedBlocks real)
      (P.decodedBlocks_positive hr hrp)
    simp_rw [P.decodedBlocks_diagonal] at he
    rw [he, P.decodedBlocks_mismatchMass hr hrp]
    exact P.actual_incorrectAccepted_mass_le hr hrp hrm
  have hj := CVQKD.V035Parallel.Classical.joint_extraction p hp hash hh ell hcard
    (P.decodedBlocks real) good W ref (P.prehashCoefficient A) d
    ((2 : ℝ) ^ (-(r : ℤ)))
    (fun z => diagonalAssembly_positive _ (fun Q => hWp (z,Q)))
    (diagonalAssembly_positive _ hsp)
    (by simpa only [ref, diagonalAssembly_trace] using hst)
    (by unfold KernelProtocol.prehashCoefficient; positivity) hadom
    (by simpa only [W, diagonalAssembly_trace, Fintype.sum_prod_type] using hWm)
    hdist hbad
  rw [complete_distance_transfer, P.actualFlagged_distance_eq_accepted,
    P.actualAccepted_distance_eq_joint]
  exact hj
