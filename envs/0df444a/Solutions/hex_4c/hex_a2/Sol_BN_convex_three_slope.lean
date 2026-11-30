-- Prove2me | solution 1 for BN.convex_three_slope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:02:16.013441+00:00
-- url     : https://prove2.me/submissions/e3370c3a-19f1-49ae-9937-e604e8021c40

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex

set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}
namespace BN
theorem _root_.solution
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) {t u v : ℝ}
    (ht : 0 < t) (htu : t < u) (huv : u < v) :
    0 ≤ (u - t) * (f v - f t) - (v - t) * (f u - f t) := by
  have hs := hf.slope_mono_adjacent (x := t) (y := u) (z := v)
    (mem_Ici.mpr ht.le) (mem_Ici.mpr (ht.trans htu |>.trans huv).le) htu huv
  have h1 : 0 < u - t := sub_pos.mpr htu
  have h2 : 0 < v - u := sub_pos.mpr huv
  rw [div_le_div_iff₀ h1 h2] at hs
  linarith
end BN
