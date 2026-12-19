-- Prove2me | solution 1 for CVQKD.Operator.isFiniteMeasure_truncatedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:16.045491+00:00
-- url     : https://prove2.me/submissions/d7b6629f-7e0f-43a8-b76f-04a95c2b9a32

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_b0.hex_12.Thm_CVQKD_Operator_truncatedDomain_subset_matrixBall
import Theorems.hex_3e.hex_3b.Thm_CVQKD_Resolution_isBounded_matrixBall
import Theorems.hex_38.hex_6a.Thm_HermitianMat_Matrix_PosSemiDef_isClosed

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem isClosed_truncatedDomain (η : ℝ) : IsClosed (truncatedDomain η) := by
  exact HermitianMat.Matrix.PosSemiDef_isClosed.preimage (continuous_const.sub
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose))

private theorem isCompact_truncatedDomain {η : ℝ} (hη : η < 1) :
    IsCompact (truncatedDomain η) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_truncatedDomain η)
    (isBounded_matrixBall.subset (truncatedDomain_subset_matrixBall hη))

private theorem truncatedMeasure_eq_withDensity (n : ℕ) {η : ℝ} (hη : η < 1) :
    truncatedMeasure n η = ((volume : Measure ParameterMatrix).restrict (truncatedDomain η)).withDensity
      (fun A => ENNReal.ofReal (CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4)) := by
  rw [truncatedMeasure, manuscriptMeasure, restrict_withDensity (measurableSet_truncatedDomain η),
    Measure.restrict_restrict (measurableSet_truncatedDomain η),
    Set.inter_eq_left.mpr (truncatedDomain_subset_matrixBall hη)]
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) {η : ℝ} (hη : η < 1) :
    IsFiniteMeasure (truncatedMeasure n η) := by
  rw [truncatedMeasure_eq_withDensity n hη]
  apply isFiniteMeasure_withDensity
  have hcont : ContinuousOn (fun A : ParameterMatrix =>
      CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4) (truncatedDomain η) := by
    apply continuousOn_const.mul
    exact (continuous_normalizingDeterminant.continuousOn.inv₀
      (fun A hA => (normalizingDeterminant_pos_of_mem
        (truncatedDomain_subset_matrixBall hη hA)).ne')).pow 4
  have hi := hcont.integrableOn_compact (μ := (volume : Measure ParameterMatrix)) (isCompact_truncatedDomain hη)
  have hf := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  simp only [Real.norm_eq_abs] at hf
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono (fun A => ENNReal.ofReal_le_ofReal
    (le_abs_self _))) hf)
