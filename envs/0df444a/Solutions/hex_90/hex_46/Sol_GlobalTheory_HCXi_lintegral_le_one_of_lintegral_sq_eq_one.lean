-- Prove2me | solution 1 for GlobalTheory.HCXi.lintegral_le_one_of_lintegral_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:18:32.658623+00:00
-- url     : https://prove2.me/submissions/4ee095a6-fb9b-4b7f-a4d5-a4690263ea35

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_38.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormal
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_GramPositiveVolumeContinuous
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_BlockEmbConjTranspose
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsCompactHaarMeasure
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Definitions.hex_f0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HalfVolumeLeviRecursionStatement
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
import Theorems.hex_bd.hex_21.Thm_GlobalTheory_HCXi_two_mul_le_one_add_sq_ennreal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi
namespace GlobalTheory.HCXi
theorem _root_.solution {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hμ : μ Set.univ = 1) (f : X → ℝ≥0∞) (hf : ∫⁻ x, f x ^ 2 ∂μ = 1) : ∫⁻ x, f x ∂μ ≤ 1 := by
  have h : 2 * ∫⁻ x, f x ∂μ ≤ 2 * 1 := by
    calc 2 * ∫⁻ x, f x ∂μ = ∫⁻ x, 2 * f x ∂μ := (lintegral_const_mul' 2 f (by simp)).symm
      _ ≤ ∫⁻ x, (1 + f x ^ 2) ∂μ := lintegral_mono fun x => two_mul_le_one_add_sq_ennreal (f x)
      _ = ∫⁻ _, 1 ∂μ + ∫⁻ x, f x ^ 2 ∂μ := lintegral_add_left measurable_const _
      _ = 2 * 1 := by rw [hf, lintegral_const, hμ]; norm_num
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h
end GlobalTheory.HCXi
