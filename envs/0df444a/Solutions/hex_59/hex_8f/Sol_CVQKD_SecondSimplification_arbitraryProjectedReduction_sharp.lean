-- Prove2me | solution 1 for CVQKD.SecondSimplification.arbitraryProjectedReduction_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:11.316876+00:00
-- url     : https://prove2.me/submissions/af0fec8f-ca80-4248-bb2f-3f7224074bfa

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_b8.hex_73.Def_CVQKD_Amplitude_ReductionSharp
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_cb.hex_6b.Thm_CVQKD_Energy_recordedTruncation_error_sharp
import Theorems.hex_e0.hex_47.Thm_CVQKD_SecondSimplification_cutoffProjectedReduction

noncomputable section

/-! The complete recovered full-record resource with a subnormalised
auxiliary reference. Gaussian integrability and finite leakage follow from the
proved component mass cap; redundant normalization fields are not assumed. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude CVQKD.Energy CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (R : ℝ) (hR : 0 < R) (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (ht : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n K η b (amplitudeResourceError n K η R ε) A cert.width (ofPositive ρ hρ) := by
  let T := ofPositive ρ hρ
  let TK := photonTruncate K T
  have hT : Positive T := hρ
  have hTK : Positive TK := photonTruncate_positive K hT
  have htK : realTrace TK ≤ 1 := (photonTruncate_trace_le K hT).trans ht
  have result := cutoffProjectedReduction n hn K η hη0 hη1 herr A hA hAi ε b cert
    (toTC TK) hTK (photonTruncate_supported K T) htK
  change SubnormalResourceConclusion n K η b (2 * Real.sqrt (deFinettiCoefficient n K η * ε))
    A cert.width TK at result
  obtain ⟨W, σPrime, hi, hp, hm, hei, he, hσm, hσn, hd⟩ := result
  have hiT := integrable_acceptedDensity n hA T
  have hiK := integrable_acceptedDensity n hA TK
  have hie := (hiT.sub hiK).norm
  have henergy := recordedTruncation_error_sharp n (by omega) K hR.le hA hB hT ht
  refine ⟨W, σPrime, hi, hp, hm, (hiT.sub hi).norm, ?_, hσm, hσn, hd⟩
  calc
    _ ≤ ∫ z, (‖acceptedDensity n A T z - acceptedDensity n A TK z‖ +
        ‖acceptedDensity n A TK z - W z‖) ∂recordMeasure n :=
      integral_mono (hiT.sub hi).norm (hie.add hei)
        (fun z => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A TK z‖ ∂recordMeasure n) +
        ∫ z, ‖acceptedDensity n A TK z - W z‖ ∂recordMeasure n := integral_add hie hei
    _ ≤ _ := add_le_add henergy he
