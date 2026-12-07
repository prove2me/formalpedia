-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.sF_decay_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:26:37.540964+00:00
-- url     : https://prove2.me/submissions/78efa50a-7e0d-447d-ba01-9d1b76a8e719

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
import Theorems.hex_97.hex_a3.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_sF_decay_ab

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
theorem _root_.solution (B : ℕ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x ξ : ℂ),
      ‖sF f x ξ‖ ≤ C * pS N f * (dd x * dd ξ) ^ (B + 1) := by
  obtain ⟨C, N, hC, h⟩ := sF_decay_ab B (B + 1)
  exact ⟨C, N, hC, fun f x ξ => by rw [mul_pow]; exact h f x ξ⟩
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
