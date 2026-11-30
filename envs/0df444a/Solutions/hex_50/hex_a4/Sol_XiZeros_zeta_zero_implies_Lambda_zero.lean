-- Prove2me | solution 1 for XiZeros.zeta_zero_implies_Lambda_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:46:28.167154+00:00
-- url     : https://prove2.me/submissions/70d5ddc8-60d6-4fe3-990c-e982551fb542

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros

set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros
namespace XiZeros
theorem _root_.solution {s : ℂ} (hs_re_pos : 0 < s.re) (_hs_re_lt : s.re < 1)
    (hzeta : riemannZeta s = 0) : completedRiemannZeta s = 0 := by
  -- Λ(s) = π^(-s/2) Γ(s/2) ζ(s) = ... * 0 = 0
  -- Use riemannZeta s = completedRiemannZeta s / Gammaℝ s
  -- Since riemannZeta s = 0 and Gammaℝ s ≠ 0 (for Re(s) > 0), we get completedRiemannZeta s = 0
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs_re_pos
    simp at hs_re_pos
  rw [riemannZeta_def_of_ne_zero hs0] at hzeta
  exact div_eq_zero_iff.mp hzeta |>.resolve_right (Gammaℝ_ne_zero_of_re_pos hs_re_pos)
end XiZeros
