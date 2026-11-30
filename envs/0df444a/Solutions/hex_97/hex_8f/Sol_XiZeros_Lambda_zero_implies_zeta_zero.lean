-- Prove2me | solution 1 for XiZeros.Lambda_zero_implies_zeta_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:46:50.048981+00:00
-- url     : https://prove2.me/submissions/3807d1cd-9abc-488b-ac5a-18731f19e358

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
theorem _root_.solution {s : ℂ} (_hs_re_pos : 0 < s.re) (_hs_re_lt : s.re < 1)
    (hs0 : s ≠ 0) (_hs1 : s ≠ 1)
    (hLambda : completedRiemannZeta s = 0) : riemannZeta s = 0 := by
  -- ζ(s) = Λ(s) / Γℝ(s), so if Λ(s) = 0 then ζ(s) = 0
  rw [riemannZeta_def_of_ne_zero hs0, hLambda, zero_div]
end XiZeros
