-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:18.24972+00:00
-- url     : https://prove2.me/submissions/a28f6e45-1906-4080-a38c-c863e1f3bb5c

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
import Theorems.hex_1f.hex_9d.Thm_RootFieldNumerics_M5_Maj_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
namespace RootFieldNumerics.M5
namespace Maj
theorem _root_.solution {f g : Polynomial ℝ} {c A d B : ℝ} (hf : Maj f c A) (hg : Maj g d B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Maj (f * g) (c * d) (A + B) := by
  intro s
  have hc := hf.nonneg
  rw [coeff_mul, (Commute.all A B).add_pow', Finset.mul_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [abs_mul]
  have h1 := mul_le_mul (hf p.1) (hg p.2) (abs_nonneg _) (by positivity)
  refine h1.trans (le_of_eq ?_)
  have hs : p.1 + p.2 = s := by simpa using hp
  subst hs
  have h2 : (((p.1 + p.2).choose p.1 : ℕ) : ℝ) * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial p.2 p.1
    rw [add_comm p.2 p.1, mul_right_comm] at this
    exact_mod_cast this
  have h3 : (p.1.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (p.2.factorial : ℝ) ≠ 0 := by positivity
  have h5 : (((p.1 + p.2).choose p.1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [← h2, nsmul_eq_mul]
  field_simp
end Maj
end RootFieldNumerics.M5
