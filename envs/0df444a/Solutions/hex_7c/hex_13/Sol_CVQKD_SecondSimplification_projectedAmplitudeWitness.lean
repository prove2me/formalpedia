-- Prove2me | solution 1 for CVQKD.SecondSimplification.projectedAmplitudeWitness
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:02.49378+00:00
-- url     : https://prove2.me/submissions/4fc48982-034b-42f2-9b36-0e2c423ebde8

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_9b.hex_fa.Thm_CVQKD_Amplitude_ae_swap_fibers
import Theorems.hex_5f.hex_16.Thm_CVQKD_Amplitude_canonicalFullAmplitudeWitness
import Theorems.hex_74.hex_6b.Thm_CVQKD_Amplitude_fullGaussianReference_joint_integrable
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

/-! The globally mass-corrected amplitude witness enters recovery through
actual canonical-copy projection. The reference loses exactly the projected
mass; it is never completed with a fallback or normalised by parameter. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ W : Records n → HermitianTC (ABFinite n K),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
      (∫ z, ‖projectedCanonicalDensity n K A (ofPositive ρ hρ) z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * ε) ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)), operator (∫ x, W (x,y) ∂volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator
          (finiteGaussianReference n cert.width (projectedReference n K cert) (normalizedMeasure n η) y)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  let C := copyProjectionCLM n K
  obtain ⟨W, hi, hp, hm, _hsupport, hei, he, hd⟩ :=
    canonicalFullAmplitudeWitness n hn K hη0 hη1 herr hA cert ρ hρ hs ht
  have hCi : Integrable (fun z => C (W z)) (recordMeasure n) := C.integrable_comp hi
  have hCp : ∀ᵐ z ∂recordMeasure n, Positive (C (W z)) :=
    hp.mono (fun _ h => copyProjectionCLM_positive n K h)
  have hri := fullGaussianReference_joint_integrable n cert.width_measurable cert.width_positive
    cert.reference_measurable cert.reference_positive cert.reference_trace
  have hrp : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      Positive (gaussianDensity n (cert.width p.1) p.2 • cert.reference p.1) := by
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.width_positive,
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae cert.reference_positive] with p hp hσ
    exact hσ.smul (gaussianDensity_nonneg n hp p.2)
  refine ⟨fun z => C (W z), hCi, hCp, ?_, ?_, ?_⟩
  · apply le_trans _ hm
    apply integral_mono_ae (traceCLM.integrable_comp hCi) (traceCLM.integrable_comp hi)
    exact hp.mono (fun z hz => copyProjectionCLM_trace_le n K hz)
  · have hreal := projectedCanonicalDensity_integrable n K hA (ofPositive ρ hρ)
    apply le_trans _ he
    apply integral_mono (hreal.sub hCi).norm hei
    intro z
    change ‖C (acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z) - C (W z)‖ ≤ _
    rw [← map_sub]
    exact copyProjectionCLM_norm_le n K _
  · filter_upwards [hi.prod_left_ae, ae_swap_fibers hp, hd,
      hri.prod_left_ae, ae_swap_fibers hrp] with y hiy hpy hdy hry hrpy
    have hCw : C (densityIntegral (fun x => W (x,y)) volume) = ∫ x, C (W (x,y)) ∂volume := by
      rw [densityIntegral_eq_bochner hiy hpy]
      exact (C.integral_comp_comm hiy).symm
    have hCr : C (mixedReference n η cert.width cert.reference y) =
        finiteGaussianReference n cert.width (projectedReference n K cert) (normalizedMeasure n η) y := by
      change C (densityIntegral (fun Λ => gaussianDensity n (cert.width Λ) y • cert.reference Λ)
        (normalizedMeasure n η)) = _
      rw [densityIntegral_eq_bochner hry hrpy, ← C.integral_comp_comm hry]
      simp only [map_smul, finiteGaussianReference, projectedReference, C]
    have ho := positiveMap_operator_mono C.toLinearMap
      (fun _ h => copyProjectionCLM_positive n K h)
      (show operator (densityIntegral (fun x => W (x,y)) volume) ≤
        operator ((deFinettiCoefficient n K η * (2 : ℝ) ^ b) • mixedReference n η cert.width cert.reference y) from
        by simpa only [map_smul] using hdy)
    change operator (C (densityIntegral (fun x => W (x,y)) volume)) ≤
      operator (C ((deFinettiCoefficient n K η * (2 : ℝ) ^ b) • mixedReference n η cert.width cert.reference y)) at ho
    simpa only [hCw, map_smul, hCr] using ho
