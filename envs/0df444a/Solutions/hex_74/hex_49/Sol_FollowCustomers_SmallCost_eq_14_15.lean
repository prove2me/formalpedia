-- Prove2me | solution 1 for FollowCustomers.SmallCost.eq_14_15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T02:59:48.463908+00:00
-- url     : https://prove2.me/submissions/04358ff9-b928-4e4e-b9fb-5f4a66ce0b5a

import Mathlib
import Definitions.hex_3e.hex_cc.Def_FollowCustomers_SmallCost_Model
open Filter Topology
open FollowCustomers.SmallCost

theorem solution (P : Params) (K xl xs A B C : ℝ) (hP : P.Standing)
    (h : Conditions P K xl xs A B C)
    (hden14 : den14 P K xl ≠ 0) (hden15 : den15 P K xs ≠ 0) :
    Eq14 P K xl xs ∧ Eq15 P K xl xs := by
  obtain ⟨hr, hσ, hδ⟩ := hP
  have hl : 0 < lam P := Real.sqrt_pos.mpr (by positivity)
  have hp0 : ∀ x, HasDerivAt (pid P) (-(2 * P.δ / 3) * (1 + P.δ * (1 - 2 * x) / 3)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + P.δ * (1 - 2 * x) / 3) (-(2 * P.δ / 3)) x := by
      have := ((((hasDerivAt_id x).const_mul 2).const_sub 1).const_mul P.δ).div_const 3 |>.const_add 1
      exact this.congr_deriv (by simp; ring)
    have := (h1.pow 2).const_mul (1/2 : ℝ)
    unfold pid
    exact this.congr_deriv (by simp; ring)
  have hpid : ∀ x, deriv (pid P) x = -(2 * P.δ / 3) * (1 + P.δ * (1 - 2 * x) / 3) :=
    fun x => (hp0 x).deriv
  have hVd : ∀ A B x, deriv (Vd P A B) x = deriv (pid P) x / P.r
      + A * lam P * Real.exp (lam P * x) - B * lam P * Real.exp (-(lam P * x)) := by
    intro A B x
    have hp : HasDerivAt (pid P) (deriv (pid P) x) x := by
      rw [hpid]; exact hp0 x
    have h2 : HasDerivAt (fun x => Real.exp (lam P * x)) (Real.exp (lam P * x) * lam P) x := by
      have := ((hasDerivAt_id x).const_mul (lam P)).exp
      simpa using this
    have h3 : HasDerivAt (fun x => Real.exp (-(lam P * x))) (Real.exp (-(lam P * x)) * (-lam P)) x := by
      have := ((hasDerivAt_id x).const_mul (lam P)).neg.exp
      simpa using this
    have := (((hp.div_const P.r).add_const (4 * P.δ ^ 2 / (9 * P.r * lam P ^ 2))).add (h2.const_mul A)).add (h3.const_mul B)
    have key : HasDerivAt (Vd P A B) (deriv (pid P) x / P.r
      + A * lam P * Real.exp (lam P * x) - B * lam P * Real.exp (-(lam P * x))) x := by
      unfold Vd
      exact this.congr_deriv (by ring)
    exact key.deriv
  have hVs : ∀ C x, deriv (Vs P C) x = C * lam P * (Real.exp (lam P * x) - Real.exp (-(lam P * x))) := by
    intro C x
    have h2 : HasDerivAt (fun x => Real.exp (lam P * x)) (Real.exp (lam P * x) * lam P) x := by
      have := ((hasDerivAt_id x).const_mul (lam P)).exp
      simpa using this
    have h3 : HasDerivAt (fun x => Real.exp (-(lam P * x))) (Real.exp (-(lam P * x)) * (-lam P)) x := by
      have := ((hasDerivAt_id x).const_mul (lam P)).neg.exp
      simpa using this
    have := ((h2.add h3).const_mul C).const_add (pis / P.r)
    have key : HasDerivAt (Vs P C) (C * lam P * (Real.exp (lam P * x) - Real.exp (-(lam P * x)))) x := by
      unfold Vs
      exact this.congr_deriv (by ring)
    exact key.deriv
  obtain ⟨e1, e2, e3, e4, e5⟩ := h
  rw [hVd, hVs] at e2
  rw [hVd, hVs] at e4
  have ha : Real.exp (lam P * (1 - xl)) = Real.exp (lam P) / Real.exp (lam P * xl) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hb : Real.exp (-(lam P * (1 - xl))) = Real.exp (lam P * xl) / Real.exp (lam P) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hc : Real.exp (lam P * (1 - xs)) = Real.exp (lam P) / Real.exp (lam P * xs) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hd : Real.exp (-(lam P * (1 - xs))) = Real.exp (lam P * xs) / Real.exp (lam P) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he : Real.exp (-(lam P * xl)) = 1 / Real.exp (lam P * xl) := by
    rw [Real.exp_neg, one_div]
  have hf : Real.exp (-(lam P * xs)) = 1 / Real.exp (lam P * xs) := by
    rw [Real.exp_neg, one_div]
  have hG : Gf P xl xs = Real.exp (lam P * xs) * Real.exp (lam P * xl) / Real.exp (lam P) := by
    unfold Gf; rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
  rw [ha, hb, he] at e2
  rw [hf] at e4
  unfold Vd Vs at e1 e3
  rw [ha, hb, he] at e1
  rw [hc, hd, hf] at e3
  rw [hc, hd] at e4
  unfold Eq14 Eq15 num14 den14 num15 den15 at *
  have ht := Real.exp_pos (lam P * xl)
  have hs := Real.exp_pos (lam P * xs)
  have hE := Real.exp_pos (lam P)
  generalize Real.exp (lam P * xl) = t at *
  generalize Real.exp (lam P * xs) = s at *
  generalize Real.exp (lam P) = e at *
  generalize lam P = l at *
  have hr' := hr.ne'
  have hl' := hl.ne'
  have ht' := ht.ne'
  have hs' := hs.ne'
  have hE' := hE.ne'
  have z1 := sub_eq_zero.mpr e1
  have z2 := sub_eq_zero.mpr e2
  have z3 := sub_eq_zero.mpr e3
  have z4 := sub_eq_zero.mpr e4
  constructor
  · 
    rw [hG, eq_div_iff hden14]
    have key : s * t / e * (pid P (1 - xl) - pis + deriv (pid P) (1 - xl) / l - P.r * K
          + 4 * P.δ ^ 2 / (9 * l ^ 2)) - (pid P xs - pis + deriv (pid P) xs / l + P.r * K + 4 * P.δ ^ 2 / (9 * l ^ 2))
        = P.r * (s * t / e * ((pid P (1 - xl) / P.r + 4 * P.δ ^ 2 / (9 * P.r * l ^ 2) + A * (e / t) + B * (t / e) - K) - (pis / P.r + C * (t + 1 / t)))
          - s * t / (e * l) * (-(deriv (pid P) (1 - xl) / P.r + A * l * (e / t) - B * l * (t / e)) - C * l * (t - 1 / t))
          - (pid P xs / P.r + 4 * P.δ ^ 2 / (9 * P.r * l ^ 2) + A * s + B * (1 / s) - (pis / P.r + C * (e / s + s / e) - K))
          - 1 / l * (deriv (pid P) xs / P.r + A * l * s - B * l * (1 / s) - (-(C * l * (e / s - s / e))))) := by
      field_simp
      ring
    linear_combination key + P.r * (s * t / e) * e1 - P.r * (s * t / (e * l)) * e2 - P.r * e3 - P.r / l * e4
  · 
    rw [hG, eq_div_iff hden15]
    have key : s * t / e * (pid P xs - pis - deriv (pid P) xs / l + P.r * K + 4 * P.δ ^ 2 / (9 * l ^ 2))
          - (pid P (1 - xl) - pis - deriv (pid P) (1 - xl) / l - P.r * K + 4 * P.δ ^ 2 / (9 * l ^ 2))
        = P.r * (-1 * ((pid P (1 - xl) / P.r + 4 * P.δ ^ 2 / (9 * P.r * l ^ 2) + A * (e / t) + B * (t / e) - K) - (pis / P.r + C * (t + 1 / t)))
          - 1 / l * (-(deriv (pid P) (1 - xl) / P.r + A * l * (e / t) - B * l * (t / e)) - C * l * (t - 1 / t))
          + s * t / e * (pid P xs / P.r + 4 * P.δ ^ 2 / (9 * P.r * l ^ 2) + A * s + B * (1 / s) - (pis / P.r + C * (e / s + s / e) - K))
          - s * t / (e * l) * (deriv (pid P) xs / P.r + A * l * s - B * l * (1 / s) - (-(C * l * (e / s - s / e))))) := by
      field_simp
      ring
    linear_combination key - P.r * e1 - P.r / l * e2 + P.r * (s * t / e) * e3 - P.r * (s * t / (e * l)) * e4

