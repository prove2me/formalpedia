-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.Unif.continuous_P6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:22.867181+00:00
-- url     : https://prove2.me/submissions/5c9cfdee-83cd-4425-bd77-739deb442239

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.GodementFE.Unif
theorem _root_.solution : Continuous P6 :=
  Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ (Fin 2 → ℂ) ℂ).continuous_seminorm i
end GlobalTheory.CompanionTheory.GodementFE.Unif
