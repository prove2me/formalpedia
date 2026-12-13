-- Prove2me | solution 1 for KLP2012.Bridges.erlangPartialFraction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:14:21.878957+00:00
-- url     : https://prove2.me/submissions/49a2cfa6-c162-4493-9c3c-fa0d7323d100

import Mathlib
noncomputable section
set_option autoImplicit false

private def P (c t : ℝ) := (c*t-101/10)*(1+t)^2+10

private theorem cubic_factor (c a b p x : ℝ)
    (hab : a≠b) (hap : a≠p) (hbp : b≠p)
    (ha : P c a=0) (hb : P c b=0) (hp : P c p=0) :
    P c x = c*(x-a)*(x-b)*(x-p) := by
  have hh :
      (P c x-c*(x-a)*(x-b)*(x-p))*(a-b)*(a-p)*(b-p) =
        P c a*(x-b)*(x-p)*(b-p)-P c b*(x-a)*(x-p)*(a-p)+
        P c p*(x-a)*(x-b)*(a-b) := by
    simp only [P]; ring
  rw [ha,hb,hp] at hh
  have he : (P c x-c*(x-a)*(x-b)*(x-p))*((a-b)*(a-p)*(b-p))=0 := by
    linear_combination hh
  rcases mul_eq_zero.mp he with h|h
  · exact sub_eq_zero.mp h
  · exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hap)) (sub_ne_zero.mpr hbp) h).elim

theorem solution (c a b p x : ℝ) (hc : c≠0)
    (hab : a≠b) (hap : a≠p) (hbp : b≠p)
    (ha : (c*a-101/10)*(1+a)^2+10=0)
    (hb : (c*b-101/10)*(1+b)^2+10=0)
    (hp : (c*p-101/10)*(1+p)^2+10=0)
    (hxa : x≠a) (hxb : x≠b) (hxp : x≠p) (hx : 1+x≠0) :
    ((1+a)^2/(c*(a-b)*(a-p)))/(x-a)+
        ((1+b)^2/(c*(b-a)*(b-p)))/(x-b)+
        ((1+p)^2/(c*(p-a)*(p-b)))/(x-p) =
      (c*x-10*(1-((1+x)⁻¹)^2)-1/10)⁻¹ := by
  have e : c*x-10*(1-((1+x)⁻¹)^2)-1/10 =
      (c*(x-a)*(x-b)*(x-p))/(1+x)^2 := by
    rw [←cubic_factor c a b p x hab hap hbp ha hb hp]
    unfold P
    field_simp
    ring
  rw [e,inv_div]
  field_simp [hc,sub_ne_zero.mpr hab,sub_ne_zero.mpr hab.symm,
    sub_ne_zero.mpr hap,sub_ne_zero.mpr hap.symm,sub_ne_zero.mpr hbp,sub_ne_zero.mpr hbp.symm,
    sub_ne_zero.mpr hxa,sub_ne_zero.mpr hxb,sub_ne_zero.mpr hxp]
  ring
