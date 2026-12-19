-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.leakedOutput_domination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:31.200497+00:00
-- url     : https://prove2.me/submissions/2388c7c9-ff46-4d75-82b0-1d3f2db323a4

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Theorems.hex_1f.hex_e0.Thm_CVQKD_Parallel_Reconciliation_selectedDensity_marginal_le

noncomputable section

/-! Finite transcript leakage from an actual continuous honest extension.
The entire old public record `C`, independent seed `F`, and data-dependent
message `M` are retained. The seed law is included in the normalized reference;
only the message alphabet is charged. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Z C F M E : Type*} [MeasurableSpace X]
  [Fintype C] [Fintype F] [Fintype M] [Nonempty M]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option linter.unusedSectionVars false

theorem solution
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (a : Z → C → F → M → X → ℝ)
    (ha : ∀ z c f m, AEStronglyMeasurable (a z c f m) μ)
    (ha0 : ∀ z c f m, ∀ᵐ x ∂μ, 0 ≤ a z c f m x)
    (ha1 : ∀ z c f m, ∀ᵐ x ∂μ, a z c f m x ≤ 1)
    (w : Z → C → X → HermitianTC E)
    (hwi : ∀ z c, Integrable (w z c) μ)
    (hwp : ∀ z c, ∀ᵐ x ∂μ, Positive (w z c x))
    (σ : C → HermitianTC E) (b : ℝ)
    (hdom : ∀ z c, operator (densityIntegral (w z c) μ) ≤ b • operator (σ c))
    (z : Z) (c : C) (f : F) (m : M) :
    operator (leakedOutput p a w μ z c f m) ≤
      (b * Fintype.card M) • operator (leakedReference p σ c f m) := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs := selectedDensity_marginal_le (ha z c f m) (ha0 z c f m)
    (ha1 z c f m) (hwi z c) (hwp z c)
  have hle := smul_le_smul_of_nonneg_left (hs.trans (hdom z c)) (hp f)
  change operator (p f • densityIntegral (selectedDensity (a z c f m) (w z c)) μ) ≤ _
  rw [map_smul]
  refine hle.trans_eq ?_
  simp only [leakedReference, map_smul, smul_smul]
  congr 1
  field_simp
