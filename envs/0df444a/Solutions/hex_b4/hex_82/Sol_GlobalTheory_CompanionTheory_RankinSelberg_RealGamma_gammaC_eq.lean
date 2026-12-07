-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.gammaC_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:53:17.198833+00:00
-- url     : https://prove2.me/submissions/eff12f7f-85d0-4ccb-b881-7b4b30e7d33d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
theorem solution : Gammaℂ = fun s => Gammaℝ s * Gammaℝ (s + 1) := by 
  funext s
  rw [Complex.Gammaℝ_mul_Gammaℝ_add_one]
