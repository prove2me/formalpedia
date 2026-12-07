-- Prove2me | solution 1 for GlobalTheory.T.partial_fourier_bound_seminorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:25:02.196485+00:00
-- url     : https://prove2.me/submissions/8a5ae681-4c8a-4c68-bb0e-0c10a5f21726

import Mathlib
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_ef.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminormStatement
import Theorems.hex_47.hex_19.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_sF_decay_unif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x ξ : ℂ),
    ‖sF f x ξ‖ ≤ C * pS N f * (dd x * dd ξ) := by
  first | exact @GlobalTheory.CompanionTheory.GodementFE.Unif.sF_decay_unif | exact GlobalTheory.CompanionTheory.GodementFE.Unif.sF_decay_unif | (intros; apply GlobalTheory.CompanionTheory.GodementFE.Unif.sF_decay_unif <;> assumption)
end _root_.GlobalTheory.T
