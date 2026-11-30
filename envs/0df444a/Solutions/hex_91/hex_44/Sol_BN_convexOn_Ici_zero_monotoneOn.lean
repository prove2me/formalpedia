-- Prove2me | solution 1 for BN.convexOn_Ici_zero_monotoneOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:59:44.319144+00:00
-- url     : https://prove2.me/submissions/391609a3-89b3-4d6c-a9c5-6c1219757137

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Theorems.hex_82.hex_b8.Thm_BN_convexOn_Ici_zero_div_monotoneOn

set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}
namespace BN
theorem _root_.solution
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0)
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) :
    MonotoneOn f (Ici 0) := by
  intro t ht u hu htu
  rcases htu.eq_or_lt with rfl | htu
  · rfl
  · rcases eq_or_lt_of_le (mem_Ici.mp ht) with ht0 | ht0
    · simpa [← ht0, hf0] using hfnn u (mem_Ici.mp hu)
    · have hu0 : 0 < u := ht0.trans htu
      have hdiv := convexOn_Ici_zero_div_monotoneOn hf hf0 ht0 hu0 htu.le
      have := (div_le_div_iff₀ ht0 hu0).mp hdiv
      have : f t * u ≤ f u * u :=
        this.trans (mul_le_mul_of_nonneg_left htu.le (hfnn u (mem_Ici.mp hu)))
      exact le_of_mul_le_mul_right this hu0
end BN
