-- Prove2me | solution 1 for CVQKD.V035.normalized_fullRecordProperties
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:32:04.711376+00:00
-- url     : https://prove2.me/submissions/269c7102-d98d-43d4-a2c8-38c9c49ca514

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_b8.hex_73.Def_CVQKD_Amplitude_ReductionSharp
import Definitions.hex_85.hex_13.Def_CVQKD_Batched_Theorem
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d8.hex_b5.Def_CVQKD_Compat_QuantumInfoGauss
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_7d.hex_0e.Def_CVQKD_HolevoScore_Certificate
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_1f.hex_8b.Def_CVQKD_HolevoScore_Kernel_Adapter
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_c7.hex_e9.Def_CVQKD_HolevoScore_MajorantGradient
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_e4.hex_c2.Def_CVQKD_SecondSimplification_Thresholds
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_da.hex_94.Def_CVQKD_V035Parallel_Optical_Recovery
import Definitions.hex_21.hex_d8.Def_CVQKD_V035_GaussianInterface
import Definitions.hex_01.hex_97.Def_CVQKD_V035_Protocol
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable
import Theorems.hex_59.hex_8f.Thm_CVQKD_SecondSimplification_arbitraryProjectedReduction_sharp
import Theorems.hex_32.hex_a4.Thm_CVQKD_SecondSimplification_gaussianEveJoint_integrable_subnormal
import Theorems.hex_b5.hex_43.Thm_CVQKD_SecondSimplification_gaussianEveReference_integrable_subnormal
import Theorems.hex_b9.hex_eb.Thm_CVQKD_SecondSimplification_gaussianEveReference_positive_subnormal
import Theorems.hex_f9.hex_96.Thm_CVQKD_SecondSimplification_mixedTraceState_density
import Theorems.hex_76.hex_88.Thm_CVQKD_SecondSimplification_mixedTraceState_positive
import Theorems.hex_af.hex_ae.Thm_CVQKD_SecondSimplification_mixedTraceState_trace
import Theorems.hex_e9.hex_f0.Thm_CVQKD_V035_eve_nontrivial_of_attack
import Theorems.hex_6c.hex_de.Thm_CVQKD_V035_gaussianReference_total_trace_le_one
import Theorems.hex_6d.hex_6b.Thm_CVQKD_V035_resourceCoefficient_eq
import Theorems.hex_51.hex_fc.Thm_CVQKD_VirtualSymmetry_deFinettiCoefficient_pos
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

section
/-! Constructive compatibility with the independent optical handoff.
The measured amplitudes and projected compression are the same actual maps.
The resource adapters preserve the identical W and sigma, including both
continuous records. They do not assume an L2 representative/Fubini certificate.
-/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components CVQKD.Amplitude CVQKD.SecondSimplification CVQKD.Resolution CVQKD.Integration CVQKD.Parallel.Reconciliation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- The already constructed joint-field reduction discharges the optical
output interface. This adapter introduces no new optical or Fubini premise. -/
private theorem subnormalResource_to_optical {n cutoff : ℕ} {η b d : ℝ}
    [IsProbabilityMeasure (normalizedMeasure n η)] (hη1 : η < 1)
    {A : Set (Records n)}
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)}
    (h : SubnormalResourceConclusion n cutoff η b d A bobVariance ρ) :
    ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
      V035Parallel.Optical.FullRecordProperties n (normalizedMeasure n η)
        bobVariance σ (acceptedDensity n A ρ) W d
          (deFinettiCoefficient n cutoff η * (2 : ℝ) ^ b) := by
  obtain ⟨W, σ, hi, hp, hm, hei, he, hσ, hσn, hd⟩ := h
  have hs : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ =>
      lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hσp := hσn.mono (fun _ hΛ => hΛ.1)
  have hσt := hσn.mono (fun _ hΛ => hΛ.2)
  have hj := gaussianEveJoint_integrable_subnormal n actual_covariance_measurable.2.1
    hs hσ hσp hσt
  exact ⟨W, σ,
    { witness_integrable := hi
      witness_positive := hp
      witness_mass := hm
      error_integrable := hei
      error_le := he
      component_measurable := hσ
      component_subnormalized := hσn
      reference_fiber_integrable := hj.prod_left_ae
      reference_integrable := gaussianEveReference_integrable_subnormal n
        actual_covariance_measurable.2.1 hs hσ hσp hσt
      reference_positive := gaussianEveReference_positive_subnormal n
        actual_covariance_measurable.2.1 hs hσ hσp hσt
      reference_mass := gaussianReference_total_trace_le_one n
        actual_covariance_measurable.2.1 hs hσ hσp hσt
      marginal_le := hd }⟩

open CVQKD.Parallel.Probability
end CVQKD.V035
end

/-! Constructive compatibility with the independent optical handoff.
The measured amplitudes and projected compression are the same actual maps.
The resource adapters preserve the identical W and sigma, including both
continuous records. They do not assume an L2 representative/Fubini certificate.
-/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.V035
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components CVQKD.Amplitude CVQKD.SecondSimplification CVQKD.Resolution CVQKD.Integration CVQKD.Parallel.Reconciliation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
open CVQKD.Parallel.Probability

theorem solution
    {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
    (P : CVQKD.V035.Protocol n m r q V)
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : CVQKD.HolevoScore.StrictPhysical reference)
    (kappaH c : ℝ) (hkappaH : 0 < kappaH)
    (hc : CVQKD.HolevoScore.explicitIntercept reference ≤ c)
    (hround : ((P.data.score.scale kappaH).difference
      (CVQKD.HolevoScore.explicitGradient reference)).psd)
    (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar) :
    ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
      V035Parallel.Optical.FullRecordProperties n (normalizedMeasure n η)
        bobVariance σ
        (P.data.toKernel.test.event.indicator (CVQKD.Channels.mixedPMDensity n sourceParameter attack))
        W (CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u)
          ((2 : ℝ) ^ (n * chiBar + CVQKD.Batched.deltaFin n cutoff η t)) := by
  have : Nontrivial E := eve_nontrivial_of_attack n sourceParameter attack
  let := normalizedMeasure_probability n P.data.toKernel.four_le_n hη0 hη1
  let cert := normalizedAmplitudeCertificates P η hη0 hη1 t u chiBar ht hu hun
    reference href kappaH c hkappaH hc hround hcap
  let ρ := mixedTraceState n sourceParameter attack
  have hρ : Positive ρ := mixedTraceState_positive n sourceParameter attack
  have hρeq : ofPositive (toTC ρ) hρ = ρ := by
    apply operator_injective
    rfl
  have result := arbitraryProjectedReduction_sharp n P.data.toKernel.four_le_n cutoff η
    hη0 hη1 herr P.data.toKernel.test.event P.data.toKernel.test.measurable_event
    P.data.toKernel.test.invariant P.data.toKernel.test.radius
    P.data.toKernel.test.radius_pos P.data.toKernel.test.energy_bound
    (CVQKD.HolevoScore.componentError t u) (exponent n chiBar t) cert
    (toTC ρ) hρ (mixedTraceState_trace n sourceParameter attack).le
  change SubnormalResourceConclusion n cutoff η (exponent n chiBar t)
    (CVQKD.Batched.epsilonRed n cutoff η P.data.A P.data.B t u)
    P.data.toKernel.test.event bobVariance (ofPositive (toTC ρ) hρ) at result
  rw [hρeq] at result
  have optical := subnormalResource_to_optical hη1 result
  rw [resourceCoefficient_eq n cutoff η t chiBar
    (deFinettiCoefficient_pos n P.data.toKernel.four_le_n cutoff hη0 hη1 herr)] at optical
  simpa only [ρ, acceptedDensity, mixedTraceState_density] using optical
