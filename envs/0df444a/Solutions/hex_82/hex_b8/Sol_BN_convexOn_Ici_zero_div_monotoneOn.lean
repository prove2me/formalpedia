-- Prove2me | solution 1 for BN.convexOn_Ici_zero_div_monotoneOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:59.067372+00:00
-- url     : https://prove2.me/submissions/f5eeaaa6-e7c0-4d5a-ac17-81601765ab20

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
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0) :
    MonotoneOn (fun t ↦ f t / t) (Ioi 0) := by
  intro t ht u hu htu
  rcases htu.eq_or_lt with rfl | htu
  · rfl
  · have hs := hf.slope_mono_adjacent (x := (0 : ℝ)) (y := t) (z := u)
      (mem_Ici.mpr le_rfl) (Ioi_subset_Ici_self hu) ht htu
    have ht0 : 0 < t := ht
    have hdiff : 0 < u - t := sub_pos.mpr htu
    simp only [hf0, sub_zero] at hs
    rw [div_le_div_iff₀ ht0 hdiff] at hs
    rw [div_le_div_iff₀ ht0 (ht0.trans htu)]
    linarith
end BN
