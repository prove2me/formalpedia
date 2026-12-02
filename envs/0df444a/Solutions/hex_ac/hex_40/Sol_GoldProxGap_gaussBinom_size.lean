-- Prove2me | solution 1 for GoldProxGap.gaussBinom_size
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:27:24.512771+00:00
-- url     : https://prove2.me/submissions/5b382c8e-b606-447e-8fab-671860686810

import Mathlib
import Definitions.hex_94.hex_66.Def_HScattered_Hyperplanes_gaussBinom

set_option autoImplicit false

private theorem a179_half_prod_lower (b : ℕ) (hb : 1 ≤ b) :
    (1/4 : ℝ) + (1/2 : ℝ)^(b+1) ≤
      ∏ i ∈ Finset.range b, (1 - (1/2 : ℝ)^(i+1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst b; norm_num
    have hb1 : 1 ≤ b := by omega
    have h := ih hb1
    have ht0 : 0 ≤ (1/2 : ℝ)^(b+1) := pow_nonneg (by norm_num) _
    have ht1 : (1/2 : ℝ)^(b+1) ≤ 1/4 := by
      calc
        (1/2 : ℝ)^(b+1) ≤ (1/2 : ℝ)^2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1/4 := by norm_num
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-(1/2:ℝ)^(b+1) by linarith)
    rw [Finset.prod_range_succ]
    have hp : (1/2 : ℝ) ^ (b+1+1) = (1/2 : ℝ)^(b+1) * (1/2) := pow_succ _ _
    rw [show b.succ + 1 = b+1+1 by omega, hp]
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]

private theorem a179_den_lower (q : ℝ) (hq : 2 ≤ q) (b : ℕ) :
    (1/4 : ℝ) < ∏ i ∈ Finset.range b, (1 - 1 / q^(b-i)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hreflect : (∏ i ∈ Finset.range b, (1-1/q^(b-i))) =
      ∏ i ∈ Finset.range b, (1-1/q^(i+1)) := by
    calc
      _ = ∏ i ∈ Finset.range b, (1-1/q^((b-1-i)+1)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [show b-i = (b-1-i)+1 by omega]
      _ = _ := Finset.prod_range_reflect (fun i => (1:ℝ)-1/q^(i+1)) b
  rw [hreflect]
  by_cases hb : b = 0
  · subst b; norm_num
  have hp := a179_half_prod_lower b (by omega)
  have hcompare : (∏ i ∈ Finset.range b, (1-(1/2:ℝ)^(i+1))) ≤
      ∏ i ∈ Finset.range b, (1-1/q^(i+1)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have h := pow_le_one₀ (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num) (n:=i+1)
      linarith
    · intro i hi
      have h : 1/q ≤ (1/2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hq
      have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/q by positivity) h (i+1)
      rw [one_div_pow] at hpow
      linarith
  have hpos : (0:ℝ) < (1/2:ℝ)^(b+1) := pow_pos (by norm_num) _
  linarith

theorem solution (q : ℝ) (hq : 2 ≤ q) (a b : ℕ) (hba : b ≤ a) :
    q ^ (b * (a - b)) ≤ HScattered.Hyperplanes.gaussBinom q a b ∧
      HScattered.Hyperplanes.gaussBinom q a b < 4 * q ^ (b * (a - b)) := by
  classical
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hq1' : 1 < q := by linarith
  have hbase : 1 ≤ q^(a-b) := one_le_pow₀ hq1
  have hbase0 : 0 ≤ q^(a-b) := pow_nonneg hq0.le _
  have hy (i : ℕ) (hi : i ∈ Finset.range b) : 1 < q^(b-i) :=
    one_lt_pow₀ hq1' (by have := Finset.mem_range.mp hi; omega)
  have hp (i : ℕ) (hi : i ∈ Finset.range b) :
      q^(a-i) = q^(a-b) * q^(b-i) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  have hden (i : ℕ) (hi : i ∈ Finset.range b) : 0 < 1-1/q^(b-i) := by
    have := hy i hi
    apply sub_pos.mpr
    exact (div_lt_one (by positivity : 0 < q^(b-i))).2 this
  have hrewrite : HScattered.Hyperplanes.gaussBinom q a b =
      ∏ i ∈ Finset.range b, ((q^(a-i)-1)/(q^(b-i)-1)) := by
    unfold HScattered.Hyperplanes.gaussBinom
    rw [if_neg (Nat.not_lt.mpr hba), ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simpa only [neg_sub] using neg_div_neg_eq (q^(a-i)-1) (q^(b-i)-1)
  have hlow (i : ℕ) (hi : i ∈ Finset.range b) :
      q^(a-b) ≤ (q^(a-i)-1)/(q^(b-i)-1) := by
    apply (le_div_iff₀ (sub_pos.mpr (hy i hi))).2
    rw [hp i hi]
    nlinarith
  have hupp (i : ℕ) (hi : i ∈ Finset.range b) :
      (q^(a-i)-1)/(q^(b-i)-1) ≤ q^(a-b)/(1-1/q^(b-i)) := by
    rw [hp i hi]
    calc
      _ ≤ (q^(a-b)*q^(b-i))/(q^(b-i)-1) :=
        div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr (hy i hi).le)
      _ = _ := by
        have hy0 : q^(b-i) ≠ 0 := ne_of_gt (pow_pos hq0 _)
        have hy1 : q^(b-i)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (hy i hi))
        have hd : 1-1/q^(b-i) ≠ 0 := ne_of_gt (hden i hi)
        field_simp
  have hconst : (∏ _i ∈ Finset.range b, q^(a-b)) = q^(b*(a-b)) := by
    simp only [Finset.prod_const, Finset.card_range, ← pow_mul]
    congr 1
    exact Nat.mul_comm _ _
  have hlowprod : q^(b*(a-b)) ≤
      ∏ i ∈ Finset.range b, ((q^(a-i)-1)/(q^(b-i)-1)) := by
    rw [← hconst]
    exact Finset.prod_le_prod (fun _ _ => hbase0) hlow
  have huppprod : (∏ i ∈ Finset.range b, ((q^(a-i)-1)/(q^(b-i)-1))) ≤
      q^(b*(a-b))/(∏ i ∈ Finset.range b, (1-1/q^(b-i))) := by
    calc
      _ ≤ ∏ i ∈ Finset.range b, q^(a-b)/(1-1/q^(b-i)) :=
        Finset.prod_le_prod (fun i hi => hbase0.trans (hlow i hi)) hupp
      _ = _ := by rw [Finset.prod_div_distrib, hconst]
  have hd := a179_den_lower q hq b
  have hd0 : (0:ℝ) < ∏ i ∈ Finset.range b, (1-1/q^(b-i)) := by linarith
  have hp0 : 0 < q^(b*(a-b)) := pow_pos hq0 _
  rw [hrewrite]
  constructor
  · exact hlowprod
  · apply huppprod.trans_lt
    apply (div_lt_iff₀ hd0).2
    nlinarith [mul_pos hp0 (show 0 < (∏ i ∈ Finset.range b, (1-1/q^(b-i)))-(1/4:ℝ) by linarith)]

