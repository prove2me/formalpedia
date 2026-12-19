-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_fAlpha_overextremizing_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:30:26.288509+00:00
-- url     : https://prove2.me/submissions/50268e08-69ee-4d7f-a759-b5259b81323e

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg

lemma fA_gen (α x y r : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hr : (1 - x) / x * ((1 - y) / y) = r) : fAlpha α x y = 1 / (1 + r ^ α) := by
  unfold fAlpha
  rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith), if_neg (by rintro (h | h) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith)]
  rw [← Real.mul_rpow (div_nonneg (by linarith) hx0.le) (div_nonneg (by linarith) hy0.le), hr]

lemma sqrt_cert_lb (M L : ℝ) (hM : 0 < M) (hL : 0 ≤ L) (h : L ^ 2 = M) : L ≤ M ^ (1/2:ℝ) := by
  rw [← h, show (1/2:ℝ) = ((2:ℕ):ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hL (by norm_num)]

lemma lb_below {x hi t : ℝ} (h : x ≤ hi) (hc : hi ≤ t) : (t - hi) ^ 2 ≤ (x - t) ^ 2 := by nlinarith
lemma lb_above {x lo t : ℝ} (h : lo ≤ x) (hc : t ≤ lo) : (lo - t) ^ 2 ≤ (x - t) ^ 2 := by nlinarith

theorem binRegret_fAlpha_overextremizing_ge (α : ℝ) (hα : 1 ≤ α) :
    (4179/100000 : ℝ) ≤ binRegret (fAlpha α) (29/100) 1 (14/25) (21/100) 1 (21/100) 1 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  rw [fA_gen α (20957/23300) (20957/23300) (5489649/439195849) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α (20957/23300) (29/100) (166353/607753) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α (29/100) (20957/23300) (166353/607753) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α (29/100) (29/100) (5041/841) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have p1 : (5489649/439195849:ℝ) ^ α ≤ 5489649/439195849 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := (5489649/439195849:ℝ)) (by norm_num) (by norm_num) hα
  have p2 : (166353/607753:ℝ) ^ α ≤ 166353/607753 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := (166353/607753:ℝ)) (by norm_num) (by norm_num) hα
  have p3 : (5041/841:ℝ) ≤ (5041/841:ℝ) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (5041/841:ℝ)) (by norm_num) hα
  have q1 : 0 ≤ (5489649/439195849:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have q2 : 0 ≤ (166353/607753:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have f1 : 439195849/444685498 ≤ 1 / (1 + (5489649/439195849:ℝ) ^ α) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have f2 : 607753/774106 ≤ 1 / (1 + (166353/607753:ℝ) ^ α) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have f3 : 1 / (1 + (5041/841:ℝ) ^ α) ≤ 841/5882 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e1 := lb_above f1 (by norm_num : (2020097/2069300:ℝ) ≤ 439195849/444685498)
  have e2 := lb_above f2 (by norm_num : (29/100:ℝ) ≤ 607753/774106)
  have e3 := lb_below f3 (by norm_num : (841/5882:ℝ) ≤ 29/100)
  have num : (4179/100000:ℝ) ≤ 144851/250000 * (439195849/444685498 - 2020097/2069300) ^ 2
      + 2 * (18249/250000 * (607753/774106 - 29/100) ^ 2) + 68651/250000 * (29/100 - 841/5882) ^ 2 := by norm_num
  linear_combination num + 144851/250000 * e1 + 2 * (18249/250000) * e2 + 68651/250000 * e3

theorem RegCI_fAlpha_overextremizing_ge :
    (((4179/100000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Ici (1:ℝ), RegCI.{u} (fAlpha α) := by
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) (29/100) 1 (by norm_num [IsStatePair]) (14/25)
    (21/100) 1 (21/100) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_fAlpha_overextremizing_ge α hα)) (le_trans h ?_)
  unfold RegCI Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I hI.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((4179/100000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Ici (1:ℝ), RegCI.{u} (fAlpha α) :=
  PriorAgnosticAgg.RegCI_fAlpha_overextremizing_ge
