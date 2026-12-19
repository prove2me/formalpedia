-- Prove2me | solution 1 for CVQKD.SecondSimplification.announcementEve_trace_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:27.86362+00:00
-- url     : https://prove2.me/submissions/a8072c6a-1475-4e49-a1c1-30b007001bc5

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_f2.hex_54.Thm_CVQKD_Parallel_Reconciliation_sum_gaussianCellMass

noncomputable section

section
/-! The literal Gaussian and finite-announcement reference laws for positive
fields with trace at most one. No component or flag is normalised. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [Fintype C] [SeparableSpace E] in
private theorem announcementEve_integrable_subnormal (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (c : C) :
    Integrable (fun l => gaussianCellMass n announce (s l) c • σ l) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_gaussianCellMass_comp n ha hs c).aestronglyMeasurable.smul hσ)
  filter_upwards [hs0, hσ0, hσ1] with l hl h0 h1
  change ‖gaussianCellMass n announce (s l) c • σ l‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianCellMass_nonneg n announce hl c),
    show ‖σ l‖ = realTrace (σ l) from h0.traceNorm_eq]
  exact (mul_le_of_le_one_right (gaussianCellMass_nonneg n announce hl c) h1).trans
    (gaussianCellMass_le_one n ha hl c)

/-- The actual cell mixture preserves the auxiliary reference mass exactly. -/
private theorem announcementEve_trace_subnormal (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∑ c, realTrace (announcementEveReference n announce s σ μ c)) = ∫ l, realTrace (σ l) ∂μ := by
  have hi (c : C) := announcementEve_integrable_subnormal n ha hs hs0 hσ hσ0 hσ1 c
  have hp (c : C) : ∀ᵐ l ∂μ, Positive (gaussianCellMass n announce (s l) c • σ l) := by
    filter_upwards [hs0, hσ0] with l hl h0
    exact h0.smul (gaussianCellMass_nonneg n announce hl c)
  calc
    _ = ∑ c, ∫ l, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ := by
      apply Finset.sum_congr rfl
      intro c _
      exact densityIntegral_trace (hi c) (hp c)
    _ = ∫ l, ∑ c, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ :=
      (integral_finsetSum _ (fun c _ => traceCLM.integrable_comp (hi c))).symm
    _ = ∫ l, realTrace (σ l) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs0] with l hl
      simp only [map_smul, smul_eq_mul, ← Finset.sum_mul, sum_gaussianCellMass n ha hl, one_mul]
end CVQKD.SecondSimplification
end

/-! The literal Gaussian and finite-announcement reference laws for positive
fields with trace at most one. No component or flag is normalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∑ c, realTrace (announcementEveReference n announce s σ μ c)) ≤ 1 := by
  rw [announcementEve_trace_subnormal n ha hs hs0 hσ hσ0 hσ1]
  have hi : Integrable σ μ := (integrable_const (1 : ℝ)).mono' hσ (by
    filter_upwards [hσ0, hσ1] with l hp ht
    exact hp.traceNorm_eq.trans_le ht)
  have h := integral_mono_ae (traceCLM.integrable_comp hi) (integrable_const (1 : ℝ)) hσ1
  change (∫ l, realTrace (σ l) ∂μ) ≤ ∫ _l : L, (1 : ℝ) ∂μ at h
  simpa using h
