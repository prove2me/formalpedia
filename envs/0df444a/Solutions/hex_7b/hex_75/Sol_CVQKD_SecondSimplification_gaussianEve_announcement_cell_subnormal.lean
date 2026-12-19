-- Prove2me | solution 1 for CVQKD.SecondSimplification.gaussianEve_announcement_cell_subnormal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:21.688125+00:00
-- url     : https://prove2.me/submissions/d9a82a26-0039-4863-aa02-016a7cfba893

import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_bb.hex_24.Thm_CVQKD_Parallel_Reconciliation_densityIntegral_fubini_symm
import Theorems.hex_a0.hex_fd.Thm_CVQKD_Parallel_Reconciliation_gaussianEveJoint_positive
import Theorems.hex_81.hex_18.Thm_CVQKD_SecondSimplification_densityIntegral_fubini
import Theorems.hex_32.hex_a4.Thm_CVQKD_SecondSimplification_gaussianEveJoint_integrable_subnormal
import Theorems.hex_09.hex_ab.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_smul_fixed

noncomputable section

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
omit [Fintype C]

theorem solution (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (c : C) :
    densityIntegral ({y | announce y = c}.indicator (gaussianEveReference n s σ μ)) volume =
      announcementEveReference n announce s σ μ c := by
  let g : L × Outcome n → HermitianTC E :=
    fun p => if announce p.2 = c then gaussianDensity n (s p.1) p.2 • σ p.1 else 0
  have hc : MeasurableSet {p : L × Outcome n | announce p.2 = c} :=
    (measurableSet_singleton c).preimage (ha.comp measurable_snd)
  have hi : Integrable g (μ.prod volume) := by
    exact (gaussianEveJoint_integrable_subnormal n hs hs0 hσ hσ0 hσ1).indicator hc
  have hp : ∀ᵐ p ∂μ.prod volume, Positive (g p) := by
    filter_upwards [gaussianEveJoint_positive n hs0 hσ0] with p h
    dsimp [g]
    split_ifs
    · exact h
    · exact positive_zero
  have hright : (fun y => densityIntegral (fun l => g (l,y)) μ) =
      {y | announce y = c}.indicator (gaussianEveReference n s σ μ) := by
    funext y
    by_cases hy : announce y = c
    · simp [g, hy, gaussianEveReference]
    · simp [g, hy]
  rw [← hright, densityIntegral_fubini_symm hi hp, CVQKD.SecondSimplification.densityIntegral_fubini hi hp]
  apply densityIntegral_congr_ae
  filter_upwards [hs0, hσ0] with l hl h0
  change densityIntegral (fun y => if announce y = c then
    gaussianDensity n (s l) y • σ l else 0) volume =
      gaussianCellMass n announce (s l) c • σ l
  have he : (fun y => if announce y = c then gaussianDensity n (s l) y • σ l else 0) =
      (fun y => gaussianCellDensity n announce (s l) c y • σ l) := by
    funext y
    simp only [gaussianCellDensity]
    split_ifs <;> simp
  rw [he]
  exact densityIntegral_smul_fixed (σ l) h0 (integrable_gaussianCellDensity n ha hl c)
    (Eventually.of_forall (gaussianCellDensity_nonneg n announce hl c))
