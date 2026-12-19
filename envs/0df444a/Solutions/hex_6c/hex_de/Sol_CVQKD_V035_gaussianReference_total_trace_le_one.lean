-- Prove2me | solution 1 for CVQKD.V035.gaussianReference_total_trace_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:19.138548+00:00
-- url     : https://prove2.me/submissions/c2458587-bb40-4ea9-a4be-4822ef712563

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_bb.hex_24.Thm_CVQKD_Parallel_Reconciliation_densityIntegral_fubini_symm
import Theorems.hex_a0.hex_fd.Thm_CVQKD_Parallel_Reconciliation_gaussianEveJoint_positive
import Theorems.hex_81.hex_18.Thm_CVQKD_SecondSimplification_densityIntegral_fubini
import Theorems.hex_32.hex_a4.Thm_CVQKD_SecondSimplification_gaussianEveJoint_integrable_subnormal
import Theorems.hex_b5.hex_43.Thm_CVQKD_SecondSimplification_gaussianEveReference_integrable_subnormal
import Theorems.hex_b9.hex_eb.Thm_CVQKD_SecondSimplification_gaussianEveReference_positive_subnormal
import Theorems.hex_09.hex_ab.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_smul_fixed

noncomputable section

section
/-! Exact mass of the continuous Gaussian--Eve reference.  The integration
is in the genuine Hermitian trace norm on arbitrary separable Eve; no finite
operator image, nonzero mass, or normalization of the fibers is assumed. -/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped ComplexOrder Classical
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.SecondSimplification

variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Integrating the continuous Gaussian record discards only that record:
the resulting operator is exactly the mixture of the original Eve fibers. -/
private theorem gaussianReference_total_operator (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    densityIntegral (gaussianEveReference n s σ μ) volume = densityIntegral σ μ := by
  have hi := gaussianEveJoint_integrable_subnormal n hs hs0 hσ hσ0 hσ1
  have hp := gaussianEveJoint_positive n hs0 hσ0
  change densityIntegral (fun y => densityIntegral
    (fun l => gaussianDensity n (s l) y • σ l) μ) volume = _
  rw [densityIntegral_fubini_symm hi hp,
    CVQKD.SecondSimplification.densityIntegral_fubini hi hp]
  apply densityIntegral_congr_ae
  filter_upwards [hs0, hσ0] with l hl h0
  rw [densityIntegral_smul_fixed (σ l) h0 (integrable_gaussianDensity n hl)
    (Eventually.of_forall (gaussianDensity_nonneg n hl)), integral_gaussianDensity n hl,
    one_smul]

/-- Exact mass identity for the same continuous reference used in the
operator bound, including a reference of mass zero. -/
private theorem gaussianReference_total_trace (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∫ y, realTrace (gaussianEveReference n s σ μ y) ∂volume) =
      ∫ l, realTrace (σ l) ∂μ := by
  have hσi : Integrable σ μ := (integrable_const (1 : ℝ)).mono' hσ (by
    filter_upwards [hσ0, hσ1] with l hp ht
    exact hp.traceNorm_eq.trans_le ht)
  rw [← densityIntegral_trace
    (gaussianEveReference_integrable_subnormal n hs hs0 hσ hσ0 hσ1)
    (gaussianEveReference_positive_subnormal n hs hs0 hσ hσ0 hσ1),
    gaussianReference_total_operator n hs hs0 hσ hσ0 hσ1,
    densityIntegral_trace hσi hσ0]
end CVQKD.V035
end

/-! Exact mass of the continuous Gaussian--Eve reference.  The integration
is in the genuine Hermitian trace norm on arbitrary separable Eve; no finite
operator image, nonzero mass, or normalization of the fibers is assumed. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped ComplexOrder Classical
open CVQKD
open CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.SecondSimplification
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∫ y, realTrace (gaussianEveReference n s σ μ y) ∂volume) ≤ 1 := by
  rw [gaussianReference_total_trace n hs hs0 hσ hσ0 hσ1]
  have hi : Integrable σ μ := (integrable_const (1 : ℝ)).mono' hσ (by
    filter_upwards [hσ0, hσ1] with l hp ht
    exact hp.traceNorm_eq.trans_le ht)
  have h := integral_mono_ae (traceCLM.integrable_comp hi)
    (integrable_const (1 : ℝ)) hσ1
  change (∫ l, realTrace (σ l) ∂μ) ≤ ∫ _l : L, (1 : ℝ) ∂μ at h
  simpa using h
