-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Parseval.GaussRep.continuous_gau
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:30:57.554815+00:00
-- url     : https://prove2.me/submissions/fee4aac0-1f23-42b0-8178-86eed8442e24

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep
theorem solution (ε : ℝ) : Continuous (GlobalTheory.CompanionTheory.Parseval.gau ε) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold GlobalTheory.CompanionTheory.Parseval.gau; first | fun_prop | continuity | measurability | simp_all | aesop)
