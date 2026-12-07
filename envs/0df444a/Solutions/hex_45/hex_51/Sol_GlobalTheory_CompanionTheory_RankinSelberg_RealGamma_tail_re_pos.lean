-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.tail_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:59:30.584492+00:00
-- url     : https://prove2.me/submissions/6395fa72-6150-4cfe-b754-c8a14aa5cb67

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
theorem solution (δ : Bool) {s : ℂ} (hs : 0 < s.re) : 0 < (s + if δ then 0 else 1 : ℂ).re := by
  cases δ <;> simp <;> linarith
