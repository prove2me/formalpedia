-- Prove2me | solution 1 for AvgCaseTI.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:39:10.689203+00:00
-- url     : https://prove2.me/submissions/6308876f-c5ca-4561-93b3-46cf54681fca

import Mathlib
import Definitions.hex_65.hex_82.Def_AvgCaseTI_cn


open Finset

namespace AvgCaseTI.P22

lemma factor_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(x + x ^ 2 / 2 + 2 / 3 * x ^ 3)) ≤ 1 - x := by
  set u := x + x ^ 2 / 2 + 2 / 3 * x ^ 3 with hu
  have hu0 : 0 ≤ u := by positivity
  have hs := Real.sum_le_exp_of_nonneg hu0 4
  simp [Finset.sum_range_succ, Nat.factorial] at hs
  have hpoly : 1 ≤ (1 - x) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
    rw [hu]
    have hx3 : 0 ≤ x ^ 3 := by positivity
    nlinarith [mul_nonneg hx3 h0, mul_nonneg (mul_nonneg hx3 h0) h0,
      mul_nonneg (mul_nonneg (mul_nonneg hx3 h0) h0) h0,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx3 h0) h0) h0) h0,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx3 h0) h0) h0) h0) h0,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx3 h0) h0) h0) h0)
        h0) h0,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx3 h0)
        h0) h0) h0) h0) h0) h0]
  have hpos : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
  calc (1 : ℝ) ≤ (1 - x) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := hpoly
    _ ≤ (1 - x) * Real.exp u := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = _ := by ring

lemma geom_le (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) (n : ℕ) :
    ∑ i ∈ range n, s ^ (i + 1) ≤ s / (1 - s) := by
  have key : ∀ n : ℕ, ∑ i ∈ range n, s ^ (i + 1) = s / (1 - s) - s ^ (n + 1) / (1 - s) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      have : (1 - s) ≠ 0 := by linarith
      field_simp
      ring
  rw [key]
  have : 0 ≤ s ^ (n + 1) / (1 - s) := div_nonneg (pow_nonneg h0 _) (by linarith)
  linarith

lemma cn_ge (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    Real.exp (-(1 / (q - 1) + 1 / (2 * (q ^ 2 - 1)) + 2 / (3 * (q ^ 3 - 1)))) ≤ cn q n := by
  set r := q⁻¹ with hr
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [hr]; rw [inv_le_comm₀ hq0 (by norm_num)]; linarith
  have hterm : ∀ i : ℕ, q ^ (-((i : ℤ) + 1)) = r ^ (i + 1) := by
    intro i
    rw [hr, inv_pow, ← zpow_natCast, ← zpow_neg]
    push_cast; rfl
  have hprod : cn q n = ∏ i ∈ range n, (1 - r ^ (i + 1)) := by
    unfold cn; exact prod_congr rfl (fun i _ => by rw [hterm])
  rw [hprod]
  have hlow : Real.exp (-(∑ i ∈ range n,
      (r ^ (i + 1) + (r ^ (i + 1)) ^ 2 / 2 + 2 / 3 * (r ^ (i + 1)) ^ 3))) ≤
      ∏ i ∈ range n, (1 - r ^ (i + 1)) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod
    · intro i _; exact (Real.exp_pos _).le
    · intro i _
      apply factor_bound _ (pow_nonneg hr0 _)
      calc r ^ (i + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 (by linarith) (by omega)
        _ ≤ 1 / 2 := by simpa using hr1
  refine le_trans ?_ hlow
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum]
  have e2 : ∀ i : ℕ, (r ^ (i + 1)) ^ 2 = (r ^ 2) ^ (i + 1) := fun i => by ring
  have e3 : ∀ i : ℕ, (r ^ (i + 1)) ^ 3 = (r ^ 3) ^ (i + 1) := fun i => by ring
  simp_rw [e2, e3]
  have r2 : r ^ 2 < 1 := by nlinarith
  have r3 : r ^ 3 < 1 := by nlinarith [pow_nonneg hr0 2]
  have g1 := geom_le r hr0 (by linarith) n
  have g2 := geom_le (r ^ 2) (by positivity) r2 n
  have g3 := geom_le (r ^ 3) (by positivity) r3 n
  have k1 : r / (1 - r) = 1 / (q - 1) := by
    rw [hr]; field_simp
  have k2 : r ^ 2 / (1 - r ^ 2) = 1 / (q ^ 2 - 1) := by
    rw [hr]; have : q ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
  have k3 : r ^ 3 / (1 - r ^ 3) = 1 / (q ^ 3 - 1) := by
    rw [hr]; have : q ^ 3 - 1 ≠ 0 := by nlinarith
    field_simp
  rw [k1] at g1; rw [k2] at g2; rw [k3] at g3
  have : 1 / (2 * (q ^ 2 - 1)) = (1 / (q ^ 2 - 1)) / 2 := by rw [div_div, mul_comm]
  have h3 : 2 / (3 * (q ^ 3 - 1)) = 2 / 3 * (1 / (q ^ 3 - 1)) := by
    rw [div_mul_div_comm, mul_one]
  rw [this, h3]
  linarith

lemma poly_bound (q : ℝ) (hq : 2 ≤ q) :
    -1 - 3 / (2 * q) - 29 / (9 * q ^ 2) ≤
      q * (-(1 / (q - 1) + 1 / (2 * (q ^ 2 - 1)) + 2 / (3 * (q ^ 3 - 1)))) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ q = t + 2 := ⟨q - 2, by linarith, by ring⟩
  have h1 : 0 < t + 2 - 1 := by linarith
  have h2 : 0 < (t + 2) ^ 2 - 1 := by nlinarith
  have h3 : 0 < (t + 2) ^ 3 - 1 := by nlinarith
  have h4 : 0 < t + 2 := by linarith
  have key : -1 - 3 / (2 * (t + 2)) - 29 / (9 * (t + 2) ^ 2) -
      (t + 2) * (-(1 / (t + 2 - 1) + 1 / (2 * ((t + 2) ^ 2 - 1)) + 2 / (3 * ((t + 2) ^ 3 - 1))))
      = -(28 * t ^ 4 + 225 * t ^ 3 + 633 * t ^ 2 + 643 * t + 48) /
        (18 * (t + 2) ^ 2 * ((t + 2) ^ 2 - 1) * ((t + 2) ^ 2 + (t + 2) + 1)) := by
    have e1 := h1.ne'; have e2 := h2.ne'; have e3 := h3.ne'; have e4 := h4.ne'
    have e5 : (t + 2) ^ 2 + (t + 2) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hnum : 0 ≤ 28 * t ^ 4 + 225 * t ^ 3 + 633 * t ^ 2 + 643 * t
      + 48 := by positivity
  have hden : 0 ≤ 18 * (t + 2) ^ 2 * ((t + 2) ^ 2 - 1) * ((t + 2) ^ 2 + (t + 2) + 1) := by
    have : 0 ≤ (t + 2) ^ 2 + (t + 2) + 1 := by positivity
    have := h1.le; have := h2.le
    positivity
  have : -(28 * t ^ 4 + 225 * t ^ 3 + 633 * t ^ 2 + 643 * t + 48) /
        (18 * (t + 2) ^ 2 * ((t + 2) ^ 2 - 1) * ((t + 2) ^ 2 + (t + 2) + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden
  linarith

end AvgCaseTI.P22

open AvgCaseTI in
theorem solution (q : ℝ) (hq : 2 ≤ q) :
    Real.exp (-1 - 3 / (2 * q) - 29 / (9 * q ^ 2)) ≤ cInf q ^ q ∧
    Real.exp (-(23 / 9)) ≤ Real.exp (-1 - 3 / (2 * q) - 29 / (9 * q ^ 2)) ∧
    Real.exp (-(23 / 9)) ≤ q * cInf q ^ q / (q - 1) := by
  have hq0 : 0 < q := by linarith
  set B := -(1 / (q - 1) + 1 / (2 * (q ^ 2 - 1)) + 2 / (3 * (q ^ 3 - 1))) with hB
  have hc : Real.exp B ≤ cInf q := le_ciInf (fun n => AvgCaseTI.P22.cn_ge q hq n)
  have h1 : Real.exp (-1 - 3 / (2 * q) - 29 / (9 * q ^ 2)) ≤ cInf q ^ q := by
    calc Real.exp (-1 - 3 / (2 * q) - 29 / (9 * q ^ 2)) ≤ Real.exp (q * B) :=
          Real.exp_le_exp.mpr (AvgCaseTI.P22.poly_bound q hq)
      _ = Real.exp B ^ q := by rw [← Real.exp_mul]; ring_nf
      _ ≤ cInf q ^ q := Real.rpow_le_rpow (Real.exp_pos _).le hc hq0.le
  have h2 : Real.exp (-(23 / 9)) ≤ Real.exp (-1 - 3 / (2 * q) - 29 / (9 * q ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have a : 3 / (2 * q) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have b : 29 / (9 * q ^ 2) ≤ 29 / 36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  refine ⟨h1, h2, ?_⟩
  have hpos : 0 ≤ cInf q ^ q := le_trans (Real.exp_pos _).le h1
  have : cInf q ^ q ≤ q * cInf q ^ q / (q - 1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith
