-- Prove2me | solution 1 for KorbinEgorov2026.sign_changing_uniform
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:41:54.772239+00:00
-- url     : https://prove2.me/submissions/0c157546-f2a1-4b25-9230-34148faa4343

import Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
import Mathlib

open KorbinEgorov2026
open Polynomial Finset

namespace P2M_67dfa9ca

lemma key (x y l : ℝ) (hl : 9 ≤ l) (hx : -1/2 ≤ x)
    (hre : x^4 - 6*x^2*y^2 + y^4 + 5*(x^3 - 3*x*y^2) + (6+l)*(x^2 - y^2) + 2*l*x + l = 0)
    (him : y * (4*x^3 - 4*x*y^2 + 5*(3*x^2 - y^2) + (6+l)*(2*x) + 2*l) = 0) : False := by
  rcases mul_eq_zero.mp him with hy | hI
  · subst hy
    have h1 : 0 ≤ x^2 * ((x+2)*(x+3)) := by
      apply mul_nonneg (sq_nonneg x); nlinarith
    have h2 : 0 < l * (x+1)^2 := by
      apply mul_pos (by linarith); nlinarith
    nlinarith
  · -- eliminate u = y^2
    have hG : -4*l^2*x^2 - 10*l^2*x - 6*l^2 - 32*l*x^4 - 160*l*x^3 - 272*l*x^2 - 180*l*x - 35*l
        - 64*x^6 - 480*x^5 - 1392*x^4 - 1960*x^3 - 1344*x^2 - 360*x = 0 := by
      linear_combination (4*x+5)^2 * hre +
        ((y^2)*(4*x+5) + (4*x^3 + 15*x^2 + 12*x + 2*l*(x+1)) - (4*x+5)*(l + 6*x^2 + 15*x + 6)) * hI
    obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ x = s - 1/2 := ⟨x + 1/2, by linarith, by ring⟩
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ l = 9 + t := ⟨l - 9, by linarith, by ring⟩
    have hpos : 0 < 64*s^6 + 288*s^5 + 32*s^4*t + 720*s^4 + 96*s^3*t + 1080*s^3 + 4*s^2*t^2
        + 152*s^2*t + 996*s^2 + 6*s*t^2 + 120*s*t + 522*s + 2*t^2 + 31*t + 101 := by positivity
    nlinarith [hpos, hG]

end P2M_67dfa9ca

theorem solution : IsUniformlyHurwitz signChangingFamily := by
  refine ⟨1/2, by norm_num, ?_⟩
  rintro q ⟨k, hk, rfl⟩ z hz
  have hl : 9 ≤ lam k := by
    unfold lam
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hk' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have h1 : 9 < Real.pi ^ 2 := by nlinarith
    have h2 : 1 ≤ (k:ℝ) ^ 2 := by nlinarith
    nlinarith
  set l := lam k with hldef
  unfold evalP at hz
  simp [Fin.sum_univ_four] at hz
  by_contra hcon
  push Not at hcon
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at hre him
  exact P2M_67dfa9ca.key z.re z.im l hl (by linarith) (by linear_combination hre) (by linear_combination him)

