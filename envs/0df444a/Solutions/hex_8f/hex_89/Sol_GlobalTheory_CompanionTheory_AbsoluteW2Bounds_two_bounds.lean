-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AbsoluteW2Bounds.two_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:41:05.099099+00:00
-- url     : https://prove2.me/submissions/457f50b7-a859-4c34-8faf-7b41c98d8476

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_ef.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminormStatement
import Definitions.hex_18.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLeStatement
import Definitions.hex_07.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegralStatement
import Definitions.hex_61.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPowStatement
import Definitions.hex_f6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecompositionStatement
import Definitions.hex_dc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnitsStatement
import Definitions.hex_0c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableUnitNormPowDecayStatement
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbsoluteW2Bounds
namespace GlobalTheory.CompanionTheory.AbsoluteW2Bounds
theorem _root_.solution {X K1 K2 s σ : ℝ} (hs : 0 < s) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (b1 : X ≤ K1 * s ^ σ) (b2 : X ≤ K2 * s ^ (σ - 1)) :
    X ≤ 2 * (K1 + K2) * (s ^ σ * (1 + s ^ 2)⁻¹ + s ^ (σ + 1) * (1 + s ^ 2)⁻¹) := by
  have hp : 0 < s ^ σ := Real.rpow_pos_of_pos hs _
  have hq : 0 < s ^ (σ + 1) := Real.rpow_pos_of_pos hs _
  have hi : 0 < (1 + s ^ 2)⁻¹ := by positivity
  rcases le_total s 1 with hs1 | hs1
  · have hd : (1 : ℝ) ≤ 2 * (1 + s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    have e1 : K1 * s ^ σ ≤ 2 * (K1 + K2) * (s ^ σ * (1 + s ^ 2)⁻¹) := by
      have : s ^ σ ≤ s ^ σ * (2 * (1 + s ^ 2)⁻¹) := le_mul_of_one_le_right hp.le hd
      calc K1 * s ^ σ ≤ K1 * (s ^ σ * (2 * (1 + s ^ 2)⁻¹)) := mul_le_mul_of_nonneg_left this h1
        _ = 2 * K1 * (s ^ σ * (1 + s ^ 2)⁻¹) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e2 : 0 ≤ 2 * (K1 + K2) * (s ^ (σ + 1) * (1 + s ^ 2)⁻¹) := by positivity
    linarith
  · have e : s ^ (σ - 1) = s ^ (σ + 1) * (s ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
      congr 1
      push_cast
      ring
    have hd2 : (s ^ 2)⁻¹ ≤ 2 * (1 + s ^ 2)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e2 : K2 * s ^ (σ - 1) ≤ 2 * (K1 + K2) * (s ^ (σ + 1) * (1 + s ^ 2)⁻¹) := by
      rw [e]
      calc K2 * (s ^ (σ + 1) * (s ^ 2)⁻¹)
          ≤ K2 * (s ^ (σ + 1) * (2 * (1 + s ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 hq.le) h2
        _ = 2 * K2 * (s ^ (σ + 1) * (1 + s ^ 2)⁻¹) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e3 : 0 ≤ 2 * (K1 + K2) * (s ^ σ * (1 + s ^ 2)⁻¹) := by positivity
    linarith
end GlobalTheory.CompanionTheory.AbsoluteW2Bounds
