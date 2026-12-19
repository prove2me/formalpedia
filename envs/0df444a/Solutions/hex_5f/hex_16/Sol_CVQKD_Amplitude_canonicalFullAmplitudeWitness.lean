-- Prove2me | solution 1 for CVQKD.Amplitude.canonicalFullAmplitudeWitness
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:24:50.931795+00:00
-- url     : https://prove2.me/submissions/753a09c2-e86d-4ae0-8c87-b163e7beb28a

import Definitions.hex_78.hex_08.Def_CVQKD_Amplitude_CanonicalLifting
import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_af.hex_8c.Def_CVQKD_Amplitude_ClippingFields
import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_40.hex_a4.Thm_CVQKD_Amplitude_actualCanonical_reconstruction
import Theorems.hex_2e.hex_03.Thm_CVQKD_Amplitude_alignedField_lifting
import Theorems.hex_7c.hex_33.Thm_CVQKD_Amplitude_averaged_marginal_domination
import Theorems.hex_74.hex_6b.Thm_CVQKD_Amplitude_fullGaussianReference_joint_integrable
import Theorems.hex_eb.hex_ea.Thm_CVQKD_Amplitude_gaussianCoefficient_pos
import Theorems.hex_f9.hex_a0.Thm_CVQKD_Purification_inputCanonical_norm_sq
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

section
/-! Full-copy coherent synthesis for the actual canonical purification.
The only generic interface is instantiated by actualAmplitudeCertificates;
no trace-class completeness, mixture interpretation, or passing normalisation
is used in this bridge. -/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration

private theorem physicalAccepted_reconstruction {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (n : ℕ) (A : Set (Records n)) {a : P → ℂ} {φ : P → PhysicalSpace n} {ψ : PhysicalSpace n}
    (hi : Integrable (fun p => a p • φ p) μ) (he : (∫ p, a p • φ p ∂μ) = ψ) (z : Records n) :
    (∫ p, a p • acceptedAmplitude n A (physicalEveEquiv n (φ p)) z ∂μ) =
      acceptedAmplitude n A (physicalEveEquiv n ψ) z := by
  by_cases hz : z ∈ A
  · let M : PhysicalSpace n →L[ℂ] CanonicalCopy n :=
      ((Real.pi ^ n)⁻¹ : ℝ) • (eveBra (opticalCoherent (recordAmplitude n z.1 z.2))).comp
        (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
    simp only [acceptedAmplitude, Set.indicator_of_mem hz]
    change (∫ p, a p • M (φ p) ∂μ) = M ψ
    have h := M.integral_comp_comm hi
    simpa only [map_smul, he] using h
  · simp only [acceptedAmplitude, Set.indicator_of_notMem hz, smul_zero, integral_zero]

section GaussianReference
variable {P H : Type*} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end GaussianReference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end CVQKD.Amplitude
end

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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ W : Records n → HermitianTC (CanonicalCopy n),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧ (∀ z, z ∉ A → W z = 0) ∧
      Integrable (fun z => ‖acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z - W z‖)
        (recordMeasure n) ∧
      (∫ z, ‖acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * ε) ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)),
        operator (densityIntegral (fun x => W (x,y)) volume) ≤
          (deFinettiCoefficient n K η * (2 : ℝ) ^ b) •
            operator (mixedReference n η cert.width cert.reference y)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  let T := ofPositive ρ hρ
  obtain ⟨h, _hmem, _he, ha, hvi, hre, _hen, hac⟩ :=
    actualCanonical_reconstruction n hn K hη0 hη1 herr ρ hρ hs ht
  let a := fun Λ => inner ℂ (normalizedCoherent n Λ) h
  let v := fun p : ParameterMatrix × Records n => componentAmplitude n A p.1 p.2
  let w := fun p : ParameterMatrix × Records n => cert.witness p.1 p.2
  let v₀ := canonicalAmplitude n K A T
  have hv : MemLp v 2 ((normalizedMeasure n η).prod (recordMeasure n)) :=
    componentAmplitude_memLp_joint n hn hη0 hη1 hA
  have hw : MemLp w 2 ((normalizedMeasure n η).prod (recordMeasure n)) := cert.witness_memLp
  have hv₀ : MemLp v₀ 2 (recordMeasure n) := acceptedAmplitude_memLp n hA _
  have heq : synthesis a v (normalizedMeasure n η) =ᵐ[recordMeasure n] v₀ := by
    apply Eventually.of_forall
    intro z
    exact physicalAccepted_reconstruction n A hvi hre z
  have hm₀ : (∫ z, ‖v₀ z‖ ^ 2 ∂recordMeasure n) ≤ 1 := by
    have hmass := acceptedAmplitude_mass_le n hA
      (physicalEveEquiv n (canonicalVector n K (inputMarginal n K ρ)))
    rw [LinearIsometryEquiv.norm_map, inputCanonical_norm_sq n K ρ hρ hs] at hmass
    exact hmass.trans ht
  have hdiff := (memLp_two_iff_integrable_sq_norm (hv.sub hw).1).mp (hv.sub hw)
  change Integrable (fun p => ‖v p - w p‖ ^ 2)
    ((normalizedMeasure n η).prod (recordMeasure n)) at hdiff
  have herror : (∫ p, ‖v p - w p‖ ^ 2 ∂(normalizedMeasure n η).prod (recordMeasure n)) ≤ ε := by
    rw [integral_prod _ hdiff]
    calc
      _ ≤ ∫ _ : ParameterMatrix, ε ∂normalizedMeasure n η :=
        integral_mono_ae hdiff.integral_prod_left (integrable_const _) cert.component_error
      _ = ε := by simp
  have hc := gaussianCoefficient_pos n hn K hη0 hη1 herr
  obtain ⟨w₀, hw₀, hwm, _hwe, hei, he, hd, hsupport⟩ :=
    alignedField_lifting hc.le ha hac hv hw hv₀ heq hm₀ herror
  let W := fun z => rankOneHermitian (w₀ z)
  have hW : Integrable W (recordMeasure n) := integrable_rankOne_field hw₀
  have hWp : ∀ᵐ z ∂recordMeasure n, Positive (W z) :=
    Eventually.of_forall (fun _ => rankOneHermitian_positive _)
  have hfi := integrable_rankOne_field hw
  have hfp : ∀ᵐ p ∂(normalizedMeasure n η).prod (recordMeasure n), Positive (rankOneHermitian (w p)) :=
    Eventually.of_forall (fun _ => rankOneHermitian_positive _)
  have hri := fullGaussianReference_joint_integrable n cert.width_measurable cert.width_positive
    cert.reference_measurable cert.reference_positive cert.reference_trace
  have hrp : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      Positive (gaussianDensity n (cert.width p.1) p.2 • cert.reference p.1) := by
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.width_positive,
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.reference_positive] with p hp hσ
    exact hσ.smul (gaussianDensity_nonneg n hp p.2)
  refine ⟨W, hW, hWp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [W, rankOneHermitian_trace] using hwm
  · intro z hz
    change rankOneHermitian (w₀ z) = 0
    rw [hsupport z (fun Λ => cert.witness_support Λ z hz), rankOne_zero]
  · simpa only [v₀, canonicalAmplitude_density, W] using hei
  · simpa only [v₀, canonicalAmplitude_density, W] using he
  · apply averaged_marginal_domination hc.le (Real.rpow_nonneg (by norm_num) _) hW hWp hfi hfp hri hrp hd
    simpa only [map_smul, smul_smul, mul_comm] using cert.component_domination
