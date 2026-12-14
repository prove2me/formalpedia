-- Prove2me | solution 1 for DigitalPrivacy.Strategy.appA2_three_regimes
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:46.801383+00:00
-- url     : https://prove2.me/submissions/b3e64cf8-fadb-4b0f-858c-00cdf03b8ebf

import Mathlib
import Definitions.hex_5a.hex_94.Def_DigitalPrivacy_Strategy_Setting

open DigitalPrivacy.Strategy

private noncomputable def rev (ρ P x : ℝ) := (1 + ρ * x) * (1 - P + P * x)
private noncomputable def revSlope (ρ P x : ℝ) := P + (1 - P) * ρ + 2 * (P * ρ) * x

private lemma rev_nonneg {ρ P x : ℝ} (hρ : 0 < ρ) (hP : 0 < P) (hP' : P ≤ 1)
    (hx : 0 ≤ x) : 0 ≤ rev ρ P x := by
  have := sub_nonneg.mpr hP'
  unfold rev
  positivity

private lemma rev_one (ρ P : ℝ) : rev ρ P 1 = 1 + ρ := by unfold rev; ring

private lemma slope_one (ρ P : ℝ) : revSlope ρ P 1 = P + ρ + P * ρ := by unfold revSlope; ring

-- An algebraic tangent inequality for the square root of the revenue factor.
private lemma tangent_bound {ρ P x y : ℝ} (hρ : 0 < ρ) (hP : 0 < P) (hP' : P ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * √(rev ρ P x) * √(rev ρ P y) ≤ 2 * rev ρ P x + revSlope ρ P x * (y - x) := by
  apply le_of_sq_le_sq
  · rw [mul_pow, mul_pow, Real.sq_sqrt (rev_nonneg hρ hP hP' hx),
        Real.sq_sqrt (rev_nonneg hρ hP hP' hy)]
    apply sub_nonneg.mp
    convert sq_nonneg ((P - (1 - P) * ρ) * (y - x)) using 1
    unfold rev revSlope
    ring
  · have := sub_nonneg.mpr hP'
    rw [show 2 * rev ρ P x + revSlope ρ P x * (y - x) =
        2 * (1 - P) + (P + (1 - P) * ρ) * (x + y) + 2 * P * ρ * x * y by
          unfold rev revSlope; ring]
    positivity

private lemma profit_zero {β : ℝ} (hb : 0 < 1 - β) (ρ ψ P C : ℝ) :
    (1 - β) * profit β ρ ψ P 0 C = rev ρ P 0 - (1 - β) * ψ * C := by
  simp only [profit, abar, if_true, rev, mul_zero, zero_mul, add_zero]
  field_simp

-- Given a supporting line k + r*y, the profit gap is a sum of nonnegative terms.
private lemma profit_gap {β ρ ψ P y C r : ℝ} (hy : y ≠ 0)
    (hD : 0 < C * (1 - β) + y ^ 2) (hr : r ^ 2 = ψ) (k : ℝ) :
    (k ^ 2 - (1 - β) * profit β ρ ψ P y C) * (C * (1 - β) + y ^ 2) =
      ((1 - β) * r * C - k * y) ^ 2 +
        (1 - β) * C * ((k + r * y) ^ 2 - rev ρ P y) := by
  have hrev : profit β ρ ψ P y C * (C * (1 - β) + y ^ 2) =
      C * rev ρ P y - ψ * C * (C * (1 - β) + y ^ 2) := by
    unfold profit abar rev
    rw [if_neg hy]
    field_simp
  rw [sub_mul, mul_assoc (1 - β), hrev, ← hr]
  ring

private lemma opt_of_support {β ρ ψ P x k : ℝ}
    (hb : 0 < 1 - β) (hψ : 0 < ψ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hq : 0 ≤ rev ρ P x) (hk : 0 ≤ k) (he : k + √ψ * x = √(rev ρ P x))
    (hs : ∀ y ∈ Set.Icc (0 : ℝ) 1, rev ρ P y ≤ (k + √ψ * y) ^ 2) :
    IsBusinessOpt β ρ ψ P x (Ch β ρ ψ P x) := by
  have hr := Real.sq_sqrt hψ.le
  have hrp : 0 < (1 - β) * √ψ := by positivity
  have hC : (1 - β) * √ψ * Ch β ρ ψ P x = k * x := by
    unfold Ch
    rw [show (1 / ψ) * (1 + ρ * x) * (1 - P + P * x) = rev ρ P x / ψ by
          unfold rev; ring, Real.sqrt_div hq, ← he]
    field_simp
    ring
  have hc : 0 ≤ Ch β ρ ψ P x := by
    apply nonneg_of_mul_nonneg_right _ hrp
    rw [hC]
    exact mul_nonneg hk hx.1
  have htop : (1 - β) * profit β ρ ψ P x (Ch β ρ ψ P x) = k ^ 2 := by
    have hsq : (k + √ψ * x) ^ 2 = rev ρ P x := by rw [he, Real.sq_sqrt hq]
    by_cases hx0 : x = 0
    · subst x
      rw [profit_zero hb]
      simpa [Ch] using hsq.symm
    · have hD := add_pos_of_nonneg_of_pos (mul_nonneg hc hb.le) (sq_pos_of_ne_zero hx0)
      have hg := profit_gap (ρ := ρ) (P := P) hx0 hD hr k
      rw [hC, hsq, sub_self, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hg
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right hD.ne')).symm
  refine ⟨⟨hx, hc⟩, ?_⟩
  rintro y C ⟨hy, hC'⟩
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [htop]
  have ht := hs y hy
  by_cases hy0 : y = 0
  · subst y
    rw [profit_zero hb]
    rw [mul_zero, add_zero] at ht
    exact (sub_le_self _ (by positivity)).trans ht
  · have hD := add_pos_of_nonneg_of_pos (mul_nonneg hC' hb.le) (sq_pos_of_ne_zero hy0)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hD
    rw [profit_gap hy0 hD hr]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hb.le hC') (sub_nonneg.mpr ht))

private lemma opt_of_slope {β ρ ψ P x : ℝ} (hS : Standing β ρ ψ P)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < rev ρ P x)
    (hd : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      revSlope ρ P x * (y - x) ≤ 2 * √(rev ρ P x) * √ψ * (y - x)) :
    IsBusinessOpt β ρ ψ P x (Ch β ρ ψ P x) := by
  obtain ⟨⟨_, hβ, _, _, hψ, _, hP'⟩, hρ, hP⟩ := hS
  let k := √(rev ρ P x) - √ψ * x
  have hs (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : √(rev ρ P y) ≤ k + √ψ * y := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * √(rev ρ P x) by positivity)).mp
    calc
      _ ≤ 2 * rev ρ P x + revSlope ρ P x * (y - x) := tangent_bound hρ hP hP' hx.1 hy.1
      _ ≤ 2 * rev ρ P x + 2 * √(rev ρ P x) * √ψ * (y - x) :=
        add_le_add le_rfl (hd y hy)
      _ = _ := by
        unfold k
        linear_combination -2 * Real.sq_sqrt hq.le
  have hk : 0 ≤ k := by
    simpa using (Real.sqrt_nonneg _).trans (hs 0 ⟨le_rfl, zero_le_one⟩)
  refine opt_of_support (sub_pos.mpr hβ) hψ hx hq.le hk (sub_add_cancel _ _) ?_
  intro y hy
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs y hy) 2
  rwa [Real.sq_sqrt (rev_nonneg hρ hP hP' hy.1)] at ht

private lemma interior_root {ρ ψ P : ℝ} (hρ : 0 < ρ) (hP : 0 < P) (hψ : 0 < ψ)
    (ha : P * ρ < ψ) (hl : psiL ρ P < ψ)
    (hh : 4 * (1 - P) * ψ < (P + (1 - P) * ρ) ^ 2) :
    0 < xiI ρ ψ P ∧ xiI ρ ψ P < 1 ∧
      revSlope ρ P (xiI ρ ψ P) ^ 2 = 4 * ψ * rev ρ P (xiI ρ ψ P) := by
  let x := xiI ρ ψ P
  have hap := mul_pos hP hρ
  have hgap := sub_pos.mpr ha
  have he : revSlope ρ P x = |P - (1 - P) * ρ| * √(ψ / (ψ - P * ρ)) := by
    unfold revSlope x xiI
    field_simp
    ring
  have hsx : 0 ≤ revSlope ρ P x := by rw [he]; positivity
  have hsq : (ψ - P * ρ) * revSlope ρ P x ^ 2 = ψ * (P - (1 - P) * ρ) ^ 2 := by
    rw [he, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    field_simp
  have diff (z : ℝ) :
      (ψ - P * ρ) * (revSlope ρ P x ^ 2 - revSlope ρ P z ^ 2) =
        P * ρ * (revSlope ρ P z ^ 2 - 4 * ψ * rev ρ P z) := by
    rw [mul_sub, hsq]
    unfold revSlope rev
    ring
  have hslt (u v : ℝ) (h : revSlope ρ P u ^ 2 < revSlope ρ P v ^ 2)
      (hv : 0 ≤ revSlope ρ P v) : u < v := by
    have ht := (abs_lt_of_sq_lt_sq' h hv).2
    unfold revSlope at ht
    exact (mul_lt_mul_iff_right₀ (show 0 < 2 * (P * ρ) by positivity)).mp
      (lt_of_add_lt_add_left ht)
  refine ⟨hslt 0 x ?_ hsx, hslt x 1 ?_ (by rw [slope_one]; positivity), ?_⟩
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ hgap.le
    rw [diff]
    apply mul_pos hap
    simp only [revSlope, rev, mul_zero, add_zero, one_mul]
    linarith only [hh]
  · have hl' := (div_lt_iff₀ (show 0 < 4 * (1 + ρ) by positivity)).mp hl
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ hgap.le
    rw [diff, slope_one, rev_one]
    exact mul_neg_of_pos_of_neg hap (by linarith only [hl'])
  · have ht := diff x
    rw [sub_self, mul_zero] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hap.ne')

theorem solution (β ρ ψ P : ℝ) (hS : Standing β ρ ψ P) :
    P * ρ ≤ psiL ρ P ∧
    (P < 1 → 4 * (1 - P) * psiL ρ P ≤ (P + (1 - P) * ρ) ^ 2) ∧
    (ψ ≤ psiL ρ P → IsBusinessOpt β ρ ψ P 1 (Ch β ρ ψ P 1)) ∧
    (psiL ρ P < ψ → 4 * (1 - P) * ψ < (P + (1 - P) * ρ) ^ 2 →
      0 < xiI ρ ψ P ∧ xiI ρ ψ P < 1 ∧
      IsBusinessOpt β ρ ψ P (xiI ρ ψ P) (Ch β ρ ψ P (xiI ρ ψ P))) ∧
    ((P + (1 - P) * ρ) ^ 2 ≤ 4 * (1 - P) * ψ → IsBusinessOpt β ρ ψ P 0 0) := by
  obtain ⟨⟨_, _, _, _, hψ, _, hP'⟩, hρ, hP⟩ := id hS
  have hc := sub_nonneg.mpr hP'
  have hden : 0 < 4 * (1 + ρ) := by positivity
  have hL : P * ρ ≤ psiL ρ P := by
    apply (le_div_iff₀ hden).mpr
    linarith only [sq_nonneg (P - (1 - P) * ρ)]
  have hs (x : ℝ) (hx : 0 ≤ x) :
      (2 * √(rev ρ P x) * √ψ) ^ 2 = 4 * ψ * rev ρ P x := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (rev_nonneg hρ hP hP' hx), Real.sq_sqrt hψ.le]
    ring
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · intro _
    unfold psiL
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    linarith only [mul_nonneg (show 0 ≤ ρ + P by positivity) (sq_nonneg (P - (1 - P) * ρ))]
  · intro hl
    have hd : 2 * √(rev ρ P 1) * √ψ ≤ revSlope ρ P 1 := by
      apply le_of_sq_le_sq _ (by rw [slope_one]; positivity)
      rw [hs 1 zero_le_one, rev_one, slope_one]
      linarith only [(le_div_iff₀ hden).mp hl]
    apply opt_of_slope hS ⟨zero_le_one, le_rfl⟩ (by rw [rev_one]; positivity)
    exact fun y hy => mul_le_mul_of_nonpos_right hd (sub_nonpos.mpr hy.2)
  · intro hl hh
    obtain ⟨hx, hx', he⟩ := interior_root hρ hP hψ (hL.trans_lt hl) hl hh
    have hd : revSlope ρ P (xiI ρ ψ P) = 2 * √(rev ρ P (xiI ρ ψ P)) * √ψ := by
      apply (sq_eq_sq₀ (by unfold revSlope; positivity) (by positivity)).mp
      rw [he, hs _ hx.le]
    refine ⟨hx, hx', opt_of_slope hS ⟨hx.le, hx'.le⟩ (by unfold rev; positivity) ?_⟩
    intro y _
    rw [hd]
  · intro hh
    have hq : 0 < rev ρ P 0 := by
      have ht := (sq_pos_of_pos (show 0 < P + (1 - P) * ρ by positivity)).trans_le hh
      simpa [rev] using pos_of_mul_pos_right (pos_of_mul_pos_left ht hψ.le) (by norm_num)
    have hd : revSlope ρ P 0 ≤ 2 * √(rev ρ P 0) * √ψ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hs 0 le_rfl]
      simp only [revSlope, rev, mul_zero, add_zero, one_mul]
      linarith only [hh]
    have hopt := opt_of_slope hS ⟨le_rfl, zero_le_one⟩ hq
      (fun y hy => mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hy.1))
    simpa [Ch] using hopt
