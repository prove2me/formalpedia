-- Prove2me | solution 1 for Noba2018.Periodic.pickKernelImaginaryPart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:45:22.563173+00:00
-- url     : https://prove2.me/submissions/a6e7dd1d-ce8c-4763-909f-b3d7dacfb0fd

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (z : ℂ) (t : ℝ) (hz : 0 < z.im) (ht : 0 < t) :
    (z / (z+(t:ℂ))).im = t*z.im / Complex.normSq (z+(t:ℂ)) ∧
    0 < (z / (z+(t:ℂ))).im := by
  have hn : z+(t:ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at hh
    exact hz.ne' hh
  have hformula : (z / (z+(t:ℂ))).im = t*z.im / Complex.normSq (z+(t:ℂ)) := by
    rw [Complex.div_im]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,← sub_div]
    congr 1
    ring
  refine ⟨hformula, ?_⟩
  rw [hformula]
  exact div_pos (mul_pos ht hz) (Complex.normSq_pos.mpr hn)

