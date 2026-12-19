-- Prove2me | solution 1 for CVQKD.SecondSimplification.gaussianEveReference_positive_subnormal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:20.959141+00:00
-- url     : https://prove2.me/submissions/60ba99e3-10e0-4840-b096-dbcdbfa831cc

import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_fd.Thm_CVQKD_Parallel_Reconciliation_gaussianEveJoint_positive
import Theorems.hex_32.hex_a4.Thm_CVQKD_SecondSimplification_gaussianEveJoint_integrable_subnormal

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
omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

theorem solution (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (gaussianEveReference n s σ μ y) := by
  have hp := Measure.ae_ae_of_ae_prod
    (measurePreserving_swap.quasiMeasurePreserving.ae (gaussianEveJoint_positive n hs0 hσ0))
  filter_upwards [(gaussianEveJoint_integrable_subnormal n hs hs0 hσ hσ0 hσ1).prod_left_ae, hp]
    with y hy hpy
  exact densityIntegral_positive hy hpy
