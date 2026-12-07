-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.rad_le_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:17:31.635663+00:00
-- url     : https://prove2.me/submissions/c2c4b4ae-d868-41fa-9537-06c8d5e5906f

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
theorem _root_.solution {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    rad s r ≤ (s ^ 2)⁻¹ * r ^ (-3 : ℝ) := by
  have e : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_cast
  rw [e]
  unfold rad
  have h1 : (1 + r ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have h2 : (1 + (r * s) ^ 2)⁻¹ ≤ ((r * s) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  calc r * ((1 + r ^ 2)⁻¹ * (1 + (r * s) ^ 2)⁻¹)
      ≤ r * ((r ^ 2)⁻¹ * ((r * s) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hr.le
    _ = _ := by field_simp
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
