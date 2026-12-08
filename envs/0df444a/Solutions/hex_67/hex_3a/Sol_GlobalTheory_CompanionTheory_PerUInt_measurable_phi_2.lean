-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PerUInt.measurable_phi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:24.17906+00:00
-- url     : https://prove2.me/submissions/2dfe871b-6278-4cc9-9e41-4eb05e5fdde1

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt
theorem solution : Measurable phi := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold phi; first | fun_prop | continuity | measurability | simp_all | aesop)
