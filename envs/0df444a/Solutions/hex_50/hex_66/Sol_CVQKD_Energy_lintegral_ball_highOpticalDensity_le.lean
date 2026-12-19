-- Prove2me | solution 1 for CVQKD.Energy.lintegral_ball_highOpticalDensity_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:52.598657+00:00
-- url     : https://prove2.me/submissions/34ffae26-fb36-42d8-aea3-7bd300cd4979

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Theorems.hex_0a.hex_2c.Thm_CVQKD_Energy_ballEffect_high_energy
import Theorems.hex_95.hex_28.Thm_CVQKD_Energy_ballEffect_quadratic
import Theorems.hex_a3.hex_11.Thm_CVQKD_Energy_eveCoordinate_photonComplement
import Theorems.hex_34.hex_37.Thm_CVQKD_Energy_photonComplement_adjoint
import Theorems.hex_9c.hex_22.Thm_CVQKD_Energy_photonCutoff_apply

noncomputable section

section
/-! The actual ball estimate with an unrestricted separable retained system.
Two nonnegative Tonelli expansions lift the full ambient operator bound,
first through Eve coordinates and then through trace-class square-root columns. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

omit [Fintype M] [DecidableEq M] [Nonempty M] in
private theorem photonComplement_norm_apply_le (K : ℕ) (v : Space M) :
    ‖(1 - photonCutoff M K : Space M →L[ℂ] _) v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro d
  simp only [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, photonCutoff_apply]
  split_ifs <;> simp

private theorem integral_ball_highOpticalAmplitude_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (v : Space M) :
    (∫ α in amplitudeBall M R,
      ‖opticalAmplitude ((1 - photonCutoff M K : Space M →L[ℂ] _) v) α‖ ^ 2
        ∂opticalMeasure M) ≤ photonBallTail (Fintype.card M) (K + 1) R * ‖v‖ ^ 2 := by
  let C : Space M →L[ℂ] Space M := 1 - photonCutoff M K
  let q := photonBallTail (Fintype.card M) (K + 1) R
  have hC : C.adjoint = C := photonComplement_adjoint K
  have hi : inner ℂ v (C (ballEffect M R (C v))) =
      inner ℂ (C v) (ballEffect M R (C v)) := by
    calc
      _ = inner ℂ v (C.adjoint (ballEffect M R (C v))) := by rw [hC]
      _ = _ := adjoint_inner_right C v _
  have hh := ((ContinuousLinearMap.le_def _ _).mp (ballEffect_high_energy K hR)).re_inner_nonneg_right v
  simp only [sub_apply, smul_apply, sandwich, comp_apply, photonComplement_adjoint] at hh
  change 0 ≤ (inner ℂ v ((q : ℂ) • (C v) - C (ballEffect M R (C v)))).re at hh
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, hi,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ballEffect_quadratic hR] at hh
  have hc : (inner ℂ v (C v)).re ≤ ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖inner ℂ v (C v)‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖C v‖ := norm_inner_le_norm v (C v)
      _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_left
        (photonComplement_norm_apply_le K v) (norm_nonneg v)
      _ = _ := (pow_two _).symm
  exact (sub_nonneg.mp hh).trans
    (mul_le_mul_of_nonneg_left hc (photonBallTail_nonneg _ _ _))

private theorem lintegral_ball_highOpticalAmplitude_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (v : Space M) :
    (∫⁻ α in amplitudeBall M R, ENNReal.ofReal
      (‖opticalAmplitude ((1 - photonCutoff M K : Space M →L[ℂ] _) v) α‖ ^ 2)
        ∂opticalMeasure M) ≤
      ENNReal.ofReal (photonBallTail (Fintype.card M) (K + 1) R) * ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_opticalAmplitude_norm_sq _).integrableOn
      (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul (photonBallTail_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal (integral_ball_highOpticalAmplitude_le K hR v)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

private theorem lintegral_ball_highOpticalBra_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (v : EveSpace (Occupation M) E) :
    (∫⁻ α in amplitudeBall M R, ENNReal.ofReal
      (‖eveBra (opticalCoherent α)
        ((1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] _) v)‖ ^ 2)
        ∂opticalMeasure M) ≤
      ENNReal.ofReal (photonBallTail (Fintype.card M) (K + 1) R) * ENNReal.ofReal (‖v‖ ^ 2) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  let : Countable κ := CVQKD.TraceClass.hilbertBasis_countable b
  calc
    _ = ∫⁻ α in amplitudeBall M R, ∑' k, ENNReal.ofReal
        (‖opticalAmplitude ((1 - photonCutoff M K : Space M →L[ℂ] _)
          (eveCoordinate (b k) v)) α‖ ^ 2) ∂opticalMeasure M := by
      apply lintegral_congr
      intro α
      rw [hilbertBasis_norm_sq_ofReal b]
      simp only [inner_eveBra, eveCoordinate_photonComplement, opticalAmplitude]
    _ = ∑' k, ∫⁻ α in amplitudeBall M R, ENNReal.ofReal
        (‖opticalAmplitude ((1 - photonCutoff M K : Space M →L[ℂ] _)
          (eveCoordinate (b k) v)) α‖ ^ 2) ∂opticalMeasure M := by
      apply lintegral_tsum
      intro k
      exact (ENNReal.continuous_ofReal.comp
        ((continuous_opticalAmplitude _).norm.pow 2)).measurable.aemeasurable
    _ ≤ ∑' k, ENNReal.ofReal (photonBallTail (Fintype.card M) (K + 1) R) *
        ENNReal.ofReal (‖eveCoordinate (b k) v‖ ^ 2) :=
      ENNReal.tsum_le_tsum (fun k => lintegral_ball_highOpticalAmplitude_le K hR _)
    _ = _ := by rw [ENNReal.tsum_mul_left, eveCoordinate_tsum_norm_sq b v]
end CVQKD.Energy
end

/-! The actual ball estimate with an unrestricted separable retained system.
Two nonnegative Tonelli expansions lift the full ambient operator bound,
first through Eve coordinates and then through trace-class square-root columns. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem solution (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫⁻ α in amplitudeBall M R, ENNReal.ofReal (realTrace
      (opticalDensity (sandwichMap (1 - evePhotonCutoff K) T) α)) ∂opticalMeasure M) ≤
      ENNReal.ofReal (photonBallTail (Fintype.card M) (K + 1) R) *
        ENNReal.ofReal (realTrace T) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := EveSpace (Occupation M) E)
  let : Countable ι := CVQKD.TraceClass.hilbertBasis_countable b
  let v := fun i => CFC.sqrt (operator T) (b i)
  let C : EveSpace (Occupation M) E →L[ℂ] _ := 1 - evePhotonCutoff K
  have hs (α : Amplitudes M) : HasSum
      (fun i => ‖eveBra (opticalCoherent α) (C (v i))‖ ^ 2)
      (realTrace (opticalDensity (sandwichMap C T) α)) := by
    simpa only [opticalDensity, sandwichMap_comp, comp_apply] using
      positive_hasSum_sandwich_trace b hT (eveBra (opticalCoherent α) ∘L C)
  have hp (α : Amplitudes M) : ENNReal.ofReal
      (realTrace (opticalDensity (sandwichMap C T) α)) =
        ∑' i, ENNReal.ofReal (‖eveBra (opticalCoherent α) (C (v i))‖ ^ 2) := by
    rw [← (hs α).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hs α).summable]
  change (∫⁻ α in amplitudeBall M R, ENNReal.ofReal
    (realTrace (opticalDensity (sandwichMap C T) α)) ∂opticalMeasure M) ≤ _
  simp_rw [hp]
  have hm (i : ι) : AEMeasurable (fun α : Amplitudes M =>
      ENNReal.ofReal (‖eveBra (opticalCoherent α) (C (v i))‖ ^ 2))
        ((opticalMeasure M).restrict (amplitudeBall M R)) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_opticalBra_apply (C (v i))).norm.pow 2)).measurable.aemeasurable
  rw [lintegral_tsum hm]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (photonBallTail (Fintype.card M) (K + 1) R) *
        ENNReal.ofReal (‖v i‖ ^ 2) :=
      ENNReal.tsum_le_tsum (fun i => lintegral_ball_highOpticalBra_le K hR _)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (positive_hasSum_sqrt_columns b hT).summable,
        (positive_hasSum_sqrt_columns b hT).tsum_eq]
