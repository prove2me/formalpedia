-- Prove2me | solution 1 for CVQKD.Energy.integrable_opticalDensity_volume
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:47.508925+00:00
-- url     : https://prove2.me/submissions/53242ad0-3d09-44c3-8094-f54ee6f66e5f

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

section
/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable [SeparableSpace E]

/-- Full normalization without a purity, rank or photon expectation premise. -/
private theorem lintegral_opticalDensity_trace
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    (∫⁻ α, ENNReal.ofReal (realTrace (opticalDensity ρ α)) ∂opticalMeasure M) =
      ENNReal.ofReal (realTrace ρ) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := EveSpace (Occupation M) E)
  let : Countable ι := CVQKD.TraceClass.hilbertBasis_countable b
  let v := fun i => CFC.sqrt (operator ρ) (b i)
  have hp (α : Amplitudes M) :
      ENNReal.ofReal (realTrace (opticalDensity ρ α)) =
        ∑' i, ENNReal.ofReal (‖eveBra (opticalCoherent α) (v i)‖ ^ 2) := by
    rw [← (opticalDensity_hasSum_trace b hρ α).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (opticalDensity_hasSum_trace b hρ α).summable]
  simp_rw [hp]
  have hm (i : ι) : AEMeasurable (fun α : Amplitudes M =>
      ENNReal.ofReal (‖eveBra (opticalCoherent α) (v i)‖ ^ 2)) (opticalMeasure M) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_opticalBra_apply (v i)).norm.pow 2)).measurable.aemeasurable
  rw [lintegral_tsum hm]
  simp_rw [lintegral_opticalBra_norm_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    (positive_hasSum_sqrt_columns b hρ).summable,
    (positive_hasSum_sqrt_columns b hρ).tsum_eq]

private theorem integrable_opticalDensity_trace
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    Integrable (fun α => realTrace (opticalDensity ρ α)) (opticalMeasure M) := by
  refine ⟨((traceCLM (H := E)).continuous.comp (continuous_opticalDensity ρ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg ((opticalDensity_positive hρ _).trace_nonneg)]
  rw [lintegral_opticalDensity_trace hρ]
  exact ENNReal.ofReal_lt_top

private theorem integrable_opticalDensity_of_positive
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    Integrable (opticalDensity ρ) (opticalMeasure M) := by
  apply (integrable_opticalDensity_trace hρ).mono'
    (continuous_opticalDensity ρ).aestronglyMeasurable
  exact Eventually.of_forall (fun α => (opticalDensity_positive hρ α).traceNorm_eq.le)

private theorem integrable_opticalDensity (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (opticalDensity ρ) (opticalMeasure M) := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := positive_decomposition ρ
  exact ((integrable_opticalDensity_of_positive hP).sub
    (integrable_opticalDensity_of_positive hQ)).congr
      (Eventually.of_forall (fun α => (opticalDensity_sub P Q α).symm))
end CVQKD.Energy
end

/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

theorem solution (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (opticalDensity ρ) volume :=
  (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp
    (integrable_opticalDensity ρ)
