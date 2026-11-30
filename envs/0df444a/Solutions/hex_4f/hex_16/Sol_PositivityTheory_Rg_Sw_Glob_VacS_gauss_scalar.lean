-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.VacS.gauss_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T11:40:34.329273+00:00
-- url     : https://prove2.me/submissions/8e09d5e6-d9fb-40b5-85d4-b233467bb283

import Mathlib
import Definitions.hex_32.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacS
namespace PositivityTheory.Rg.Sw.Glob.VacS
theorem _root_.solution (b : ℂ) (hb : 0 < b.re) (s : ℝ) (w : ℂ) :
    ∫ y : ℂ, cexp (-b * ((‖y‖ ^ 2 : ℝ) : ℂ)) * cexp (I * ((2 * s : ℝ) : ℂ) * (((starRingEnd ℂ w) * y).re : ℂ)) =
      ((Real.pi : ℂ) / b) * cexp (-((s : ℂ) ^ 2) * ((‖w‖ ^ 2 : ℝ) : ℂ) / b) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) hb (I * ((2 * s : ℝ) : ℂ)) w
  have hf : (Module.finrank ℝ ℂ : ℂ) / 2 = 1 := by
    rw [Complex.finrank_real_complex]; norm_num
  rw [hf, cpow_one] at h
  have e1 : ∀ y : ℂ, cexp (-b * ((‖y‖ ^ 2 : ℝ) : ℂ)) * cexp (I * ((2 * s : ℝ) : ℂ) * (((starRingEnd ℂ w) * y).re : ℂ)) =
      cexp (-b * (‖y‖ : ℂ) ^ 2 + I * ((2 * s : ℝ) : ℂ) * ((inner ℝ w y : ℝ) : ℂ)) := by
    intro y
    rw [← Complex.exp_add, Complex.inner, mul_comm (starRingEnd ℂ w) y]
    push_cast
    ring_nf
  simp_rw [e1]
  rw [h]
  congr 1
  congr 1
  push_cast
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
end PositivityTheory.Rg.Sw.Glob.VacS
