-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.gammaC_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:59:28.925561+00:00
-- url     : https://prove2.me/submissions/1d016f87-1b61-4682-a5b9-4ad88f13e8ca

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
theorem solution {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have heq : Complex.Gammaℂ = fun z : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z := by
    funext z; exact Complex.Gammaℂ_def z
  rw [heq]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (2 * Real.pi : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl h2pi)
  have h2 : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma _ fun m hm => ?_
    have hre := congr_arg Complex.re hm
    simp at hre
    linarith
  exact ((differentiableAt_const 2).mul h1).mul h2
