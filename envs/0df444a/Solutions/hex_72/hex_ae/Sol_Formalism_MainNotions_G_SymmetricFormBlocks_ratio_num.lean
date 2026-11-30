-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.ratio_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:35:11.273462+00:00
-- url     : https://prove2.me/submissions/06af792c-d9b1-440f-bed0-3c1c059e2e4d

import Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts
import Theorems.hex_66.hex_4f.Thm_Formalism_MainNotions_G_CountingStatementReduction_choose_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (x y r : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (h : (r : ℝ) * ((y : ℝ) - x) ≤ 3 * x) :
    (((y + r).choose r : ℕ) : ℝ) ≤ Real.exp 3 * (((x + r).choose r : ℕ) : ℝ) := by
  have h1 := choose_ratio r x y hx hxy
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hq : (y : ℝ) / x ≤ Real.exp (((y : ℝ) - x) / x) := by
    have := Real.add_one_le_exp (((y : ℝ) - x) / x)
    have e : ((y : ℝ) - x) / x + 1 = (y : ℝ) / x := by field_simp; ring
    linarith
  have hq0 : 0 ≤ (y : ℝ) / x := by positivity
  have h2 : ((y : ℝ) / x) ^ r ≤ Real.exp 3 := by
    calc ((y : ℝ) / x) ^ r ≤ Real.exp (((y : ℝ) - x) / x) ^ r := pow_le_pow_left₀ hq0 hq r
      _ = Real.exp ((r : ℝ) * (((y : ℝ) - x) / x)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 3 := by
          apply Real.exp_le_exp.2
          rw [← mul_div_assoc, div_le_iff₀ hx0]
          exact h
  calc (((y + r).choose r : ℕ) : ℝ) ≤ ((y : ℝ) / x) ^ r * (((x + r).choose r : ℕ) : ℝ) := h1
    _ ≤ Real.exp 3 * (((x + r).choose r : ℕ) : ℝ) := by gcongr
end Formalism.MainNotions.G.SymmetricFormBlocks
