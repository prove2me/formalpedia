-- Prove2me | solution 1 for CVQKD.Amplitude.fullGaussianReference_joint_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:23:29.775532+00:00
-- url     : https://prove2.me/submissions/66a97594-57cb-494c-9041-57629d6b49d0

import Definitions.hex_78.hex_08.Def_CVQKD_Amplitude_CanonicalLifting
import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_bd.hex_42.Thm_CVQKD_VirtualSymmetry_integrable_gaussianDensity_joint

noncomputable section

/-! Full-copy coherent synthesis for the actual canonical purification.
The only generic interface is instantiated by actualAmplitudeCertificates;
no trace-class completeness, mixture interpretation, or passing normalisation
is used in this bridge. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration
variable {P H : Type*} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution (n : ℕ) {s : P → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ p ∂μ, 0 < s p) {σ : P → HermitianTC H}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ p ∂μ, Positive (σ p))
    (hσ1 : ∀ᵐ p ∂μ, realTrace (σ p) = 1) :
    Integrable (fun p : P × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by
  apply (integrable_gaussianDensity_joint n hs hs0).mono'
    ((measurable_gaussianDensity_comp n hs).aestronglyMeasurable.smul hσ.comp_fst)
  filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hs0,
    MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hσ0,
    MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hσ1] with p hp h0 h1
  change ‖gaussianDensity n (s p.1) p.2 • σ p.1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_nonneg n hp _),
    show ‖σ p.1‖ = realTrace (σ p.1) from h0.traceNorm_eq, h1, mul_one]
