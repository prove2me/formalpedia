-- Prove2me | solution 1 for BoundedPrimeGap.zhangLemma2_O4_asymptotic_v3c
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-18T15:25:02.028331+00:00
-- url     : https://prove2.me/submissions/01096bfd-b0c9-4ad3-9e67-d445cd1b9f2e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3
import Theorems.hex_1b.hex_81.Thm_BoundedPrimeGap_zhangLemma2_A1_analytic_continuation_v3c
import Theorems.hex_95.hex_0b.Thm_BoundedPrimeGap_zhangLemma2_O4_extension_residue_v3c

open Filter
open Topology
open Complex
open BoundedPrimeGap

theorem solution
    (hO3 : ∀ {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (x : ℕ) (c : ℝ), 1 < c →
      Tendsto (fun T : ℝ => zhangLemma2ContourIntegralFull h x d c T)
        atTop (𝓝 (zhangA1Sum h x d)))
    {k : ℕ} (h : Fin k → ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, d ≠ 0 → (d : ℝ) < zhangD x →
      ‖zhangA1Sum h x d -
        (zhangTheta1Local h d 0 / (Nat.factorial zhangL0 : ℂ)) *
          (Real.log (zhangD x / (d : ℝ)) : ℂ) ^ zhangL0‖
      ≤ C * (Real.log (x : ℝ)) ^ zhangL0 := by
  exact zhangLemma2_O4_extension_residue_v3c
    (@zhangLemma2_A1_analytic_continuation_v3c) hO3 h
