-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.gaussianEveJoint_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:41.450926+00:00
-- url     : https://prove2.me/submissions/cabca8ab-d26b-4414-8a06-e6d7d678b307

import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_ce.hex_58.Def_CVQKD_Parallel_Reconciliation_PrehashTransport
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option linter.unusedSectionVars false

theorem solution (n : ℕ) {s : L → ℝ}
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) :
    ∀ᵐ p : L × Outcome n ∂μ.prod volume,
      Positive (gaussianDensity n (s p.1) p.2 • σ p.1) := by
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0] with p hp h0
  exact h0.smul (gaussianDensity_nonneg n hp _)
