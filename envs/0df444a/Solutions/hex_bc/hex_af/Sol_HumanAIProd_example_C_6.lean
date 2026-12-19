-- Prove2me | solution 1 for HumanAIProd.example_C_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:50.377276+00:00
-- url     : https://prove2.me/submissions/232f3269-c5fe-414c-a1a9-ecacd96a3999

import Mathlib
import Definitions.hex_24.hex_7d.Def_MDPFinance_FinancialMarkets_Utility

open Set Filter MDPFinance.FinancialMarkets

theorem solution (a b : ℝ) (ha : a < 0) (hb : 0 < b) (x : ℝ) (hx : 0 < x)
    (hreg1 : 0 < a * x + b) (hreg2 : a * x + b < Real.sqrt b)
    (hreg3 : 2 * a * x + b < (a * x + b) ^ 2) :
    0 ≤ Real.exp (a * x) * x ^ b ∧
      0 < deriv (fun y => Real.exp (a * y) * y ^ b) x ∧
      deriv (deriv (fun y => Real.exp (a * y) * y ^ b)) x < 0 ∧
      0 < deriv (arrowPrattCoefficient (fun y => Real.exp (a * y) * y ^ b)) x := by
  let p := fun y : ℝ => Real.exp (a*y) * y^b
  let z := fun y : ℝ => a*y+b
  have hz (y : ℝ) : HasDerivAt z a y := by
    simpa [z] using! (((hasDerivAt_id' y).const_mul a).add_const b)
  have hp (y : ℝ) (hy : 0 < y) : HasDerivAt p (p y * z y / y) y := by
    convert! ((hasDerivAt_id' y).const_mul a).exp.mul
      (Real.hasDerivAt_rpow_const (p := b) (Or.inl hy.ne')) using 1
    dsimp [p,z]
    rw [Real.rpow_sub_one hy.ne']
    field_simp
  have hp2 (y : ℝ) (hy : 0 < y) : deriv (deriv p) y = p y * (z y ^ 2 - b) / y^2 := by
    have hd : HasDerivAt (fun t => p t * z t / t) (p y * (z y ^ 2 - b) / y^2) y := by
      convert! ((hp y hy).mul (hz y)).div (hasDerivAt_id' y) hy.ne' using 1
      unfold z
      simp only [Pi.mul_apply]
      field_simp
      ring
    apply HasDerivAt.deriv (hd.congr_of_eventuallyEq _)
    filter_upwards [lt_mem_nhds hy] with t ht using (hp t ht).deriv
  have pos (y : ℝ) (hy : 0 < y) : 0 < p y := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hy _)
  change 0 < z x at hreg1
  have hd : HasDerivAt (fun y => (b-z y^2)/(y*z y))
      (b * (z x ^ 2 - (2*a*x + b))/(x*z x)^2) x := by
    convert! (((hz x).pow 2).const_sub b).div ((hasDerivAt_id' x).mul (hz x))
      (mul_pos hx hreg1).ne' using 1
    dsimp [z]
    ring
  have he : arrowPrattCoefficient p =ᶠ[nhds x] (fun y => (b-z y^2)/(y*z y)) := by
    filter_upwards [lt_mem_nhds hx, (hz x).continuousAt.eventually (lt_mem_nhds hreg1)] with y hy hy'
    change 0 < z y at hy'
    have hpy := pos y hy
    unfold arrowPrattCoefficient
    rw [hp2 y hy, (hp y hy).deriv]
    field_simp
    ring
  change 0 ≤ p x ∧ 0 < deriv p x ∧ deriv (deriv p) x < 0 ∧ 0 < deriv (arrowPrattCoefficient p) x
  rw [(hp x hx).deriv, hp2 x hx, (hd.congr_of_eventuallyEq he).deriv]
  have hs := pow_lt_pow_left₀ hreg2 hreg1.le (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt hb.le] at hs
  exact ⟨(pos x hx).le,div_pos (mul_pos (pos x hx) hreg1) hx,
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pos x hx) (sub_neg.2 hs)) (sq_pos_of_pos hx),
    div_pos (mul_pos hb (sub_pos.2 hreg3)) (sq_pos_of_pos (mul_pos hx hreg1))⟩
