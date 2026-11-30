-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.C_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:43.758345+00:00
-- url     : https://prove2.me/submissions/232d47ed-dff8-4b3c-aad2-0f87311ed597

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_C

open Real

lemma hs_congr {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum g a) (e : ∀ n, f n = g n) (ea : b = a) :
    HasSum f b := by
  rw [show f = g from funext e, ea]; exact h

/-- `u^(2n+1)/(2n+1)!`. -/
noncomputable def tt (n : ℕ) (u : ℝ) : ℝ := u ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

lemma s_sinh_mul (c u : ℝ) :
    HasSum (fun n : ℕ => c ^ (2 * n + 1) * tt n u) (Real.sinh (c * u)) := by
  have := Real.hasSum_sinh (c * u)
  refine hs_congr this (fun n => ?_) rfl
  unfold tt
  rw [mul_pow]
  ring

lemma s_ucosh2 (u : ℝ) :
    HasSum (fun n : ℕ => (2 * (n : ℝ) + 1) * 4 ^ n * tt n u) (u * Real.cosh (2 * u)) := by
  have := (Real.hasSum_cosh (2 * u)).mul_left u
  refine hs_congr this (fun n => ?_) rfl
  unfold tt
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [Nat.factorial_succ, mul_pow, h4]
  push_cast
  field_simp
  ring

lemma s_u2sinh (c u : ℝ) (hc : c ≠ 0) :
    HasSum (fun n : ℕ => (2 * (n : ℝ)) * (2 * n + 1) * c ^ (2 * n + 1) / c ^ 2 * tt n u)
      (u ^ 2 * Real.sinh (c * u)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
  have := (Real.hasSum_sinh (c * u)).mul_left (u ^ 2)
  refine hs_congr this (fun n => ?_) rfl
  unfold tt
  have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
  rw [e, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma s_u3cosh (u : ℝ) :
    HasSum (fun n : ℕ => (2 * (n : ℝ) + 1) * (2 * n) * (2 * n - 1) * tt n u)
      (u ^ 3 * Real.cosh u) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  have := (Real.hasSum_cosh u).mul_left (u ^ 3)
  refine hs_congr this (fun n => ?_) rfl
  unfold tt
  have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
  rw [e, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Coefficients of the series of `H + u/2 + 3u³`. -/
noncomputable def Bc (n : ℕ) : ℝ :=
  ((3 : ℝ) ^ (2 * n + 1) - 3) / 4 + (2 * (n : ℝ) + 1) * 4 ^ n / 2
    + 2 * (n : ℝ) * (2 * n + 1) * (5 + 4 ^ n / 2) - 6 * (2 * (n : ℝ) + 1) * (2 * n) * (2 * n - 1)

lemma s_all (u : ℝ) :
    HasSum (fun n : ℕ => Bc n * tt n u)
      ((Real.sinh (3 * u) - 3 * Real.sinh (1 * u)) / 4 + (1 / 2) * (u * Real.cosh (2 * u))
        + 5 * (u ^ 2 * Real.sinh (1 * u)) + u ^ 2 * Real.sinh (2 * u)
        - 6 * (u ^ 3 * Real.cosh u)) := by
  have h := (((((s_sinh_mul 3 u).sub ((s_sinh_mul 1 u).mul_left 3)).div_const 4).add
    ((s_ucosh2 u).mul_left (1 / 2))).add ((s_u2sinh 1 u one_ne_zero).mul_left 5)).add
    (s_u2sinh 2 u two_ne_zero) |>.sub ((s_u3cosh u).mul_left 6)
  refine hs_congr h (fun n => ?_) rfl
  unfold Bc
  have h2 : (2 : ℝ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [h2]
  simp only [one_pow, div_one]
  ring

/-- The function `H` of the paper. -/
noncomputable def Hf (u : ℝ) : ℝ :=
  Real.sinh u ^ 3 + u * Real.sinh u ^ 2 + u ^ 2 * (5 + 2 * Real.cosh u) * Real.sinh u
    - 3 * u ^ 3 * (2 * Real.cosh u + 1)

lemma Hf_eq (u : ℝ) :
    Hf u = (Real.sinh (3 * u) - 3 * Real.sinh (1 * u)) / 4 + (1 / 2) * (u * Real.cosh (2 * u))
        + 5 * (u ^ 2 * Real.sinh (1 * u)) + u ^ 2 * Real.sinh (2 * u)
        - 6 * (u ^ 3 * Real.cosh u) - u / 2 - 3 * u ^ 3 := by
  have h3 : Real.sinh (3 * u) = 4 * Real.sinh u ^ 3 + 3 * Real.sinh u := Real.sinh_three_mul u
  have hc2 : Real.cosh (2 * u) = Real.cosh u ^ 2 + Real.sinh u ^ 2 := Real.cosh_two_mul u
  have hs2 : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := Real.sinh_two_mul u
  have hk : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := Real.cosh_sq u
  rw [h3, hc2, hs2, one_mul]
  unfold Hf
  linear_combination (-u / 2) * hk

lemma Bc_pos (m : ℕ) : 0 < Bc (m + 3) := by
  unfold Bc
  push_cast
  have h9 : (3 : ℝ) ^ (2 * (m + 3) + 1) = 2187 * 9 ^ m := by
    rw [show 2 * (m + 3) + 1 = 2 * m + 7 by ring, pow_add, pow_mul]; norm_num; ring
  have h4 : (4 : ℝ) ^ (m + 3) = 64 * 4 ^ m := by rw [pow_add]; norm_num; ring
  rw [h9, h4]
  have hx : 1 + (m : ℝ) * 3 ≤ (1 + 3) ^ m := one_add_mul_le_pow (by norm_num) m
  norm_num at hx
  have h9' : (1 : ℝ) ≤ 9 ^ m := one_le_pow₀ (by norm_num)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : 0 ≤ ((m : ℝ) + 3) * (2 * ((m : ℝ) + 3) + 1) * (64 * 4 ^ m - 24 * ((m : ℝ) + 3) + 12) := by
    apply mul_nonneg (by positivity)
    nlinarith
  have h4p : (0 : ℝ) < 4 ^ m := by positivity
  nlinarith [key, h9', h4p, hm]

lemma tt_pos (n : ℕ) {u : ℝ} (hu : 0 < u) : 0 < tt n u := by
  unfold tt; positivity

lemma Hf_pos {u : ℝ} (hu : 0 < u) : 0 < Hf u := by
  have hs := s_all u
  rw [← hasSum_nat_add_iff' 3] at hs
  have e : ∑ i ∈ Finset.range 3, Bc i * tt i u = u / 2 + 3 * u ^ 3 := by
    simp [Finset.sum_range_succ, Bc, tt, Nat.factorial]
    norm_num
    ring
  rw [e] at hs
  have hpos : ∀ n, 0 ≤ Bc (n + 3) * tt (n + 3) u :=
    fun n => (mul_pos (Bc_pos n) (tt_pos _ hu)).le
  have := le_hasSum hs 0 (fun j _ => hpos j)
  have h0 : 0 < Bc (0 + 3) * tt (0 + 3) u := mul_pos (Bc_pos 0) (tt_pos _ hu)
  rw [Hf_eq]
  linarith

/-- Simplified form of `C`. -/
noncomputable def F (u : ℝ) : ℝ :=
  (1 + Real.cosh u) * (Real.sinh u ^ 2 + 2 * u * Real.cosh u * Real.sinh u - 3 * u ^ 2) /
    (4 * u * Real.sinh u ^ 3)

lemma hasDerivAt_F {u : ℝ} (hu : 0 < u) :
    HasDerivAt F (-(1 + Real.cosh u) * Hf u / (4 * u ^ 2 * Real.sinh u ^ 4)) u := by
  have hS := Real.hasDerivAt_sinh u
  have hK := Real.hasDerivAt_cosh u
  have hid := hasDerivAt_id u
  have hsp : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hD : 4 * u * Real.sinh u ^ 3 ≠ 0 := by positivity
  have h := ((hK.const_add 1).mul (((hS.pow 2).add (((hid.const_mul 2).mul hK).mul hS)).sub
    ((hid.pow 2).const_mul 3))).div ((hid.const_mul 4).mul (hS.pow 3)) hD
  have h2 : HasDerivAt F _ u := h
  refine h2.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id]
  norm_num
  have hk : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := Real.cosh_sq u
  rw [div_eq_div_iff (by positivity) (by positivity)]
  unfold Hf
  set S := Real.sinh u
  set K := Real.cosh u
  linear_combination ((4 * u ^ 2 * S ^ 4) * (4 * S ^ 2 * u *
    (-4 * K * S * u - S ^ 2 - 2 * S * u + 3 * u ^ 2))) * hk

lemma F_strictAnti : StrictAntiOn F (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_F hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 0 < x := hx
    rw [(hasDerivAt_F hx').deriv]
    have hsp : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx'
    have hH := Hf_pos hx'
    have hc : 0 < 1 + Real.cosh x := by have := Real.cosh_pos x; linarith
    have : 0 < (1 + Real.cosh x) * Hf x / (4 * x ^ 2 * Real.sinh x ^ 4) := by positivity
    rw [neg_mul, neg_div]
    linarith

lemma C_eq_F {u : ℝ} (hu : 0 < u) :
    (1 / (4 * u ^ 2) + Real.cosh u / (2 * u * Real.sinh u) -
        3 / (4 * Real.sinh u ^ 2)) * (u * Real.cosh (u / 2) / Real.sinh (u / 2)) = F u := by
  have hsp : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hap : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hcoth : Real.cosh (u / 2) / Real.sinh (u / 2) = (1 + Real.cosh u) / Real.sinh u := by
    rw [div_eq_div_iff hap.ne' hsp.ne']
    have e1 : Real.sinh u = 2 * Real.sinh (u / 2) * Real.cosh (u / 2) := by
      rw [← Real.sinh_two_mul]; ring_nf
    have e2 : Real.cosh u = Real.cosh (u / 2) ^ 2 + Real.sinh (u / 2) ^ 2 := by
      rw [← Real.cosh_two_mul]; ring_nf
    rw [e1, e2]
    linear_combination (Real.sinh (u / 2)) * Real.cosh_sq (u / 2)
  rw [mul_div_assoc, hcoth]
  unfold F
  field_simp
  ring

end ZG_C

theorem solution :
    StrictAntiOn (fun u : ℝ => (1 / (4 * u ^ 2) + Real.cosh u / (2 * u * Real.sinh u) -
        3 / (4 * Real.sinh u ^ 2)) * (u * Real.cosh (u / 2) / Real.sinh (u / 2)))
      (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only
  rw [ZG_C.C_eq_F ha, ZG_C.C_eq_F hb]
  exact ZG_C.F_strictAnti ha hb hab
