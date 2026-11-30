-- Prove2me | solution 1 for BN.row3_one_two_minors_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:07:50.378126+00:00
-- url     : https://prove2.me/submissions/5104f348-52c9-4a9b-9003-a0a07007a217

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Theorems.hex_82.hex_b8.Thm_BN_convexOn_Ici_zero_div_monotoneOn
import Theorems.hex_91.hex_44.Thm_BN_convexOn_Ici_zero_monotoneOn
import Theorems.hex_b6.hex_f2.Thm_BN_row3_nonneg

set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}
namespace BN
theorem _root_.solution
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0)
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) {t u : ℝ}
    (ht : 0 < t) (htu : t ≤ u) :
    (∀ j : Fin 3, 0 ≤ row3 f t j) ∧
      0 ≤ u - t ∧ 0 ≤ f u - f t ∧ 0 ≤ t * f u - u * f t := by
  refine ⟨row3_nonneg hfnn ht, sub_nonneg.mpr htu, ?_, ?_⟩
  · have := convexOn_Ici_zero_monotoneOn hf hf0 hfnn (mem_Ici.mpr ht.le)
      (mem_Ici.mpr (ht.le.trans htu)) htu
    exact sub_nonneg.mpr this
  · have hu : 0 < u := ht.trans_le htu
    have hdiv := convexOn_Ici_zero_div_monotoneOn hf hf0 ht hu htu
    linarith [(div_le_div_iff₀ ht hu).mp hdiv]
end BN
