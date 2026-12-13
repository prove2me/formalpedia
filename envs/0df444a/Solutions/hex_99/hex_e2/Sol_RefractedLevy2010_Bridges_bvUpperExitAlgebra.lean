-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvUpperExitAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:46:30.138495+00:00
-- url     : https://prove2.me/submissions/42afd474-894f-46d7-a20c-ab6602d6e2b2

import Mathlib

theorem solution (p V W w : ℝ → ℝ) (b a : ℝ) (hba : b ≤ a)
    (hW : 0 < W b) (hV0 : 0 < V 0) (hVa : 0 < V (a-b)) (hWa : 0 < w a)
    (hbelow : ∀ x : ℝ, 0 ≤ x → x ≤ b → p x = W x / W b * p b ∧ w x = W x)
    (habove : ∀ x : ℝ, b ≤ x → x ≤ a →
      p x = V (x-b)/V (a-b) + (p b/W b)*(w x - V (x-b)/V (a-b)*w a))
    (hwb : w b = W b) (x : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) :
    p x = w x / w a := by
  have hs := habove b le_rfl hba
  rw [sub_self,hwb] at hs
  have hPb : p b = W b/w a := by
    have hR : V 0/V (a-b) ≠ 0 := div_ne_zero hV0.ne' hVa.ne'
    have he : (V 0/V (a-b))*(1-p b/W b*w a) = 0 := by
      have hs' : p b - (V 0/V (a-b) + p b/W b*(W b - V 0/V (a-b)*w a)) = 0 :=
        sub_eq_zero.mpr hs
      have hCancel : p b/W b*W b = p b := div_mul_cancel₀ _ hW.ne'
      have hh : (V 0/V (a-b))*(1-p b/W b*w a) =
        (V 0/V (a-b) + p b/W b*(W b - V 0/V (a-b)*w a)) - p b := by
        linear_combination -hCancel
      exact hh.trans (sub_eq_zero.mpr hs.symm)
    have hZero := (mul_eq_zero.mp he).resolve_left hR
    apply (eq_div_iff hWa.ne').2
    field_simp [hW.ne'] at hZero
    linarith
  rcases le_total x b with h|h
  · rw [(hbelow x hx h).1,(hbelow x hx h).2,hPb]
    field_simp [hW.ne',hWa.ne']
  · rw [habove x h hxa,hPb]
    field_simp [hW.ne',hVa.ne',hWa.ne']
    <;> ring
