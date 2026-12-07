-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.GG_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:53:16.271309+00:00
-- url     : https://prove2.me/submissions/e1554676-1206-4752-9400-073186371999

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
theorem solution {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) : Ad3.R.GG k s ≠ 0 := by 
  have hne : ∀ z : ℂ, 0 < z.re → Complex.Gammaℂ z ≠ 0 := fun z hz => by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hz)
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
    exact Complex.exp_ne_zero _
  have hs' : 0 < (s + k - 1).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact mul_ne_zero (hne s hs) (hne (s + k - 1) hs')
