-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.log_one_add_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:29.53728+00:00
-- url     : https://prove2.me/submissions/5337fa8e-1a6b-44dc-81a4-ba58567427b3

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Definitions.hex_d3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL2BoundComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerGL2Bound
namespace GlobalTheory.CompanionTheory.WhittakerGL2Bound
theorem _root_.solution (Y : ℝ) (hY : 0 < Y) :
    Real.log (1 + Y⁻¹) ≤ Real.log 2 + |Real.log Y| := by
  have hYi : 0 < Y⁻¹ := inv_pos.2 hY
  rcases le_total 1 Y with h | h
  · have h2 : 1 + Y⁻¹ ≤ 2 := by
      have := inv_le_one_of_one_le₀ h
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    linarith [abs_nonneg (Real.log Y)]
  · have h2 : 1 + Y⁻¹ ≤ 2 * Y⁻¹ := by
      have := (one_le_inv₀ hY).2 h
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) hYi.ne', Real.log_inv] at h3
    linarith [neg_le_abs (Real.log Y)]
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
