-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.norm_cosh_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:31.690167+00:00
-- url     : https://prove2.me/submissions/85cf5948-e047-4fc9-a450-e8d26aa69f39

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.exp |w.re| := by
  have h : Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 := by
    rw [← Complex.two_cosh]; ring
  rw [h, norm_div, Complex.norm_ofNat]
  have h1 := norm_add_le (Complex.exp w) (Complex.exp (-w))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
  have h2 : Real.exp w.re ≤ Real.exp |w.re| := Real.exp_le_exp.2 (le_abs_self _)
  have h3 : Real.exp (-w.re) ≤ Real.exp |w.re| := Real.exp_le_exp.2 (neg_le_abs _)
  linarith [h1, h2, h3]
end GlobalTheory.CompanionTheory.WaveCurve
