-- Prove2me | solution 1 for PairwiseQHT.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:40:17.922682+00:00
-- url     : https://prove2.me/submissions/6d283743-e967-4d13-a457-b7a994417a76

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder
open PairwiseQHT

set_option autoImplicit false


namespace PQ2S
open MeasureTheory Set


lemma Qnn {J : Type*} [Fintype J] (w a : J → ℝ) (ha : ∀ j, 0 < a j) :
    0 ≤ ∑ j, ∑ k, w j * w k / (a j + a k) := by
  have hint : ∀ j k, ∫ t in Ioi (0:ℝ), Real.exp (-(a j + a k) * t) = 1 / (a j + a k) := by
    intro j k
    have : -(a j + a k) < 0 := by have := ha j; have := ha k; linarith
    rw [integral_exp_mul_Ioi this]
    have h2 : a j + a k ≠ 0 := by have := ha j; have := ha k; linarith
    have h3 : -(a j + a k) ≠ 0 := neg_ne_zero.mpr h2
    simp only [mul_zero, Real.exp_zero]
    field_simp
  have hi : ∀ j k, IntegrableOn (fun t : ℝ => Real.exp (-(a j + a k) * t)) (Ioi 0) := by
    intro j k
    exact integrableOn_exp_mul_Ioi (by have := ha j; have := ha k; linarith) 0
  have e : ∑ j, ∑ k, w j * w k / (a j + a k)
      = ∫ t in Ioi (0:ℝ), (∑ j, w j * Real.exp (-(a j) * t)) ^ 2 := by
    have : ∀ t : ℝ, (∑ j, w j * Real.exp (-(a j) * t)) ^ 2
        = ∑ j, ∑ k, w j * w k * Real.exp (-(a j + a k) * t) := by
      intro t; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show -(a j + a k) * t = -(a j) * t + -(a k) * t by ring, Real.exp_add]; ring
    simp_rw [this]
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => (hi j k).const_mul _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ (fun k _ => (hi j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hint]; ring
  rw [e]
  exact setIntegral_nonneg measurableSet_Ioi (fun t _ => sq_nonneg _)


theorem B1 {J : Type*} [Fintype J] (y c : J → ℝ) (hy : ∀ j, 0 < y j) (hc : ∀ j, 0 ≤ c j)
    (hc1 : ∑ j, c j = 1) (x : ℝ) (hx : 0 ≤ x) :
    ∑ j, (x - y j) ^ 2 / (x + y j) * c j ≤
      x ^ 2 * ∑ j, ∑ k, 2 * c j * c k / (y j + y k) - 2 * x + ∑ j, y j * c j := by
  have hxy : ∀ j, 0 < x + y j := fun j => by have := hy j; linarith
  set h : J → ℝ := fun j => y j / (x + y j) with hh
  have e1 : ∑ j, (x - y j) ^ 2 / (x + y j) * c j
      = x * ∑ j, c j + ∑ j, y j * c j - 4 * x * ∑ j, c j * h j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hxy j).ne'
    simp only [hh]; field_simp; ring
  have s1 : ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * ((h j + h k) / 2) := by
    have a1 : ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * h j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hc1]; ring
    have a2 : ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * h k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hc1]; ring
    have : ∑ j, ∑ k, c j * c k * ((h j + h k) / 2)
        = (∑ j, ∑ k, c j * c k * h j + ∑ j, ∑ k, c j * c k * h k) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this, ← a1, ← a2]; ring
  have s3 : ∑ j, ∑ k, c j * c k * (3 * x) = 3 * x := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hc1]; ring
  set u : J → ℝ := fun j => c j * ((x - y j) / (x + y j)) with hu
  have hQ := Qnn u y hy
  have hsq : (∑ j, u j) ^ 2 = ∑ j, ∑ k, u j * u k := by rw [sq, Finset.sum_mul_sum]
  have f1 : x ^ 2 * ∑ j, ∑ k, 2 * c j * c k / (y j + y k)
      = ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have f2 : 4 * x * ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * (2 * x * (h j + h k)) := by
    rw [s1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have f4 : ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k) - 3 * x + 2 * x * (h j + h k))
      = x * ((∑ j, u j) ^ 2 + 2 * x * ∑ j, ∑ k, u j * u k / (y j + y k)) := by
    rw [hsq]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hxy j).ne'; have h2 := (hxy k).ne'
    have h3 : y j + y k ≠ 0 := by have := hy j; have := hy k; linarith
    simp only [hu, hh]
    field_simp
    ring
  have f5 : ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k) - 3 * x + 2 * x * (h j + h k))
      = ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k)) - ∑ j, ∑ k, c j * c k * (3 * x)
        + ∑ j, ∑ k, c j * c k * (2 * x * (h j + h k)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfin : 0 ≤ x * ((∑ j, u j) ^ 2 + 2 * x * ∑ j, ∑ k, u j * u k / (y j + y k)) := by
    positivity
  rw [hc1] at e1
  rw [e1]
  linarith


lemma Qnn0 {J : Type*} [Fintype J] (w a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hw : ∀ j, a j = 0 → w j = 0) :
    0 ≤ ∑ l, ∑ j, 2 / (a j + a l) * (w j * w l) := by
  set a' : J → ℝ := fun j => if a j = 0 then 1 else a j with ha'def
  have ha' : ∀ j, 0 < a' j := by
    intro j; simp only [ha'def]; split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne (ha j) (Ne.symm h)
  have e : ∑ l, ∑ j, 2 / (a j + a l) * (w j * w l) =
      2 * ∑ l, ∑ j, w l * w j / (a' l + a' j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : a j = 0
    · simp [hw j hj]
    by_cases hl : a l = 0
    · simp [hw l hl]
    simp only [ha'def, if_neg hj, if_neg hl]
    rw [add_comm (a l) (a j)]
    ring
  rw [e]
  have := Qnn w a' ha'
  linarith

lemma sqrt_ineq (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) ^ 2 / (x + y) := by
  have hxy : 0 < x + y := by linarith
  rw [le_div_iff₀ hxy]
  have hs := Real.sq_sqrt hx.le
  have ht := Real.sq_sqrt hy
  have hs0 := Real.sqrt_nonneg x
  have ht0 := Real.sqrt_nonneg y
  set s := Real.sqrt x
  set t := Real.sqrt y
  rw [← hs, ← ht]
  nlinarith [mul_nonneg (mul_nonneg hs0 ht0) (sq_nonneg (s - t))]

lemma perI {J : Type*} [Fintype J] (x : ℝ) (hx : 0 ≤ x) (y c : J → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) (hvan : 0 < x → ∀ j, y j = 0 → c j = 0) :
    ∑ j, (Real.sqrt x - Real.sqrt (y j)) ^ 2 * c j ≤
      x ^ 2 * ∑ l, ∑ j, 2 / (y j + y l) * (c j * c l) - 2 * x + ∑ j, y j * c j := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0
    have : ∀ j, (Real.sqrt 0 - Real.sqrt (y j)) ^ 2 * c j = y j * c j := by
      intro j
      rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (hy j)]
    simp only [this]
    ring_nf
    rfl
  · set y' : J → ℝ := fun j => if y j = 0 then 1 else y j with hy'def
    have hy' : ∀ j, 0 < y' j := by
      intro j; simp only [hy'def]; split_ifs with h
      · exact one_pos
      · exact lt_of_le_of_ne (hy j) (Ne.symm h)
    have hB := B1 y' c hy' hc hc1 x hx
    have e1 : ∑ j, (x - y' j) ^ 2 / (x + y' j) * c j = ∑ j, (x - y j) ^ 2 / (x + y j) * c j := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : y j = 0
      · simp [hvan hpos j hj]
      · simp only [hy'def, if_neg hj]
    have e2 : ∑ j, ∑ k, 2 * c j * c k / (y' j + y' k) =
        ∑ l, ∑ j, 2 / (y j + y l) * (c j * c l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : y j = 0
      · simp [hvan hpos j hj]
      by_cases hl : y l = 0
      · simp [hvan hpos l hl]
      simp only [hy'def, if_neg hj, if_neg hl]
      ring
    have e3 : ∑ j, y' j * c j = ∑ j, y j * c j := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : y j = 0
      · simp [hvan hpos j hj]
      · simp only [hy'def, if_neg hj]
    have hs : ∑ j, (Real.sqrt x - Real.sqrt (y j)) ^ 2 * c j ≤
        ∑ j, (x - y j) ^ 2 / (x + y j) * c j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (sqrt_ineq x (y j) hpos (hy j)) (hc j))
    rw [e1, e2, e3] at hB
    linarith

noncomputable def Gf {n : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin n → ℂ) (i k : Fin n) : ℝ :=
  ∑ l, ∑ j, 2 / (y j + y l) * ((a i j * (starRingEnd ℂ) (a i l)) *
    (starRingEnd ℂ) (a k j * (starRingEnd ℂ) (a k l))).re

lemma nsq (z : ℂ) (r : ℝ) : ‖z - (r : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * r * z.re + r ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma re_mul_conj_self (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma zsq {n : ℕ} (x : Fin n → ℝ) (w : Fin n → ℂ) :
    ‖∑ i, (x i : ℂ) * w i‖ ^ 2 = ∑ i, ∑ k, x i * x k * (w i * (starRingEnd ℂ) (w k)).re := by
  rw [← re_mul_conj_self, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [map_mul, Complex.conj_ofReal]
  rw [show (x i : ℂ) * w i * ((x k : ℂ) * (starRingEnd ℂ) (w k)) =
    ((x i * x k : ℝ) : ℂ) * (w i * (starRingEnd ℂ) (w k)) by push_cast; ring]
  rw [Complex.re_ofReal_mul]

lemma sum4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ l, ∑ j, ∑ i, ∑ k, f l j i k = ∑ i, ∑ k, ∑ l, ∑ j, f l j i k := by
  calc ∑ l, ∑ j, ∑ i, ∑ k, f l j i k = ∑ l, ∑ i, ∑ j, ∑ k, f l j i k :=
        Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
    _ = ∑ i, ∑ l, ∑ j, ∑ k, f l j i k := Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ k, ∑ j, f l j i k :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => Finset.sum_comm))
    _ = ∑ i, ∑ k, ∑ l, ∑ j, f l j i k :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

theorem rhs_expand {n : ℕ} (x y : Fin n → ℝ) (a : Fin n → Fin n → ℂ)
    (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, ∑ j, ‖a i j‖ ^ 2 = 1)
    (h3 : ∀ i j, 0 < x i → y j = 0 → a i j = 0) :
    (∑ l, ∑ j, 2 / (y j + y l) *
        ‖(∑ i, (x i : ℂ) * (a i j * (starRingEnd ℂ) (a i l))) -
          (((if j = l then y l else 0 : ℝ)) : ℂ)‖ ^ 2) =
      (∑ i, ∑ k, x i * x k * Gf y a i k) - 2 * ∑ i, x i + ∑ l, y l := by
  have hterm : ∀ l j, 2 / (y j + y l) *
      ‖(∑ i, (x i : ℂ) * (a i j * (starRingEnd ℂ) (a i l))) -
        (((if j = l then y l else 0 : ℝ)) : ℂ)‖ ^ 2 =
      2 / (y j + y l) * ‖∑ i, (x i : ℂ) * (a i j * (starRingEnd ℂ) (a i l))‖ ^ 2 -
        2 / (y j + y l) * (2 * (if j = l then y l else 0) *
          (∑ i, (x i : ℂ) * (a i j * (starRingEnd ℂ) (a i l))).re -
            (if j = l then y l else 0) ^ 2) := by
    intro l j; rw [nsq]; ring
  have hdiag : ∀ l, ∑ j, 2 / (y j + y l) * (2 * (if j = l then y l else 0) *
          (∑ i, (x i : ℂ) * (a i j * (starRingEnd ℂ) (a i l))).re -
            (if j = l then y l else 0) ^ 2) = 2 * ∑ i, x i * ‖a i l‖ ^ 2 - y l := by
    intro l
    rw [Fintype.sum_eq_single l (fun j hj => by simp [hj])]
    rw [if_pos rfl]
    have hre : (∑ i, (x i : ℂ) * (a i l * (starRingEnd ℂ) (a i l))).re =
        ∑ i, x i * ‖a i l‖ ^ 2 := by
      rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Complex.re_ofReal_mul, re_mul_conj_self]
    rw [hre]
    by_cases hyl : y l = 0
    · have : ∀ i, x i * ‖a i l‖ ^ 2 = 0 := by
        intro i
        rcases eq_or_lt_of_le (hx i) with h0 | hpos
        · rw [← h0, zero_mul]
        · rw [h3 i l hpos hyl, norm_zero]; ring
      simp [hyl, this]
    · field_simp
      ring
  have hT1 : ∑ l, ∑ j, 2 / (y j + y l) *
      ‖∑ i, (x i : ℂ) * (a i j * (starRingEnd ℂ) (a i l))‖ ^ 2 =
      ∑ i, ∑ k, x i * x k * Gf y a i k := by
    simp only [zsq, Gf, Finset.mul_sum]
    rw [sum4]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hT2 : ∑ l, 2 * ∑ i, x i * ‖a i l‖ ^ 2 = 2 * ∑ i, x i := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum, h1 i, mul_one]
  simp only [hterm, Finset.sum_sub_distrib, hdiag]
  rw [hT1, hT2]
  ring

lemma Gf_nonneg {n : ℕ} (x y : Fin n → ℝ) (a : Fin n → Fin n → ℂ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h3 : ∀ i j, 0 < x i → y j = 0 → a i j = 0) (i k : Fin n) :
    0 ≤ x i * x k * Gf y a i k := by
  rcases eq_or_lt_of_le (hx i) with h0 | hpos
  · rw [← h0]; simp
  · apply mul_nonneg (mul_nonneg (hx i) (hx k))
    set γ : Fin n → ℂ := fun j => a i j * (starRingEnd ℂ) (a k j) with hγ
    have e : Gf y a i k = ∑ l, ∑ j, 2 / (y j + y l) * ((γ j).re * (γ l).re) +
        ∑ l, ∑ j, 2 / (y j + y l) * ((γ j).im * (γ l).im) := by
      simp only [Gf]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro l _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← mul_add]
      congr 1
      have : a i j * (starRingEnd ℂ) (a i l) * (starRingEnd ℂ) (a k j * (starRingEnd ℂ) (a k l)) =
          γ j * (starRingEnd ℂ) (γ l) := by
        simp only [hγ, map_mul, Complex.conj_conj]; ring
      rw [this, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hw : ∀ j, y j = 0 → γ j = 0 := by
      intro j hj; simp only [hγ, h3 i j hpos hj, zero_mul]
    rw [e]
    apply add_nonneg
    · exact Qnn0 (fun j => (γ j).re) y hy (fun j hj => by simp [hw j hj])
    · exact Qnn0 (fun j => (γ j).im) y hy (fun j hj => by simp [hw j hj])

lemma Gf_diag {n : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin n → ℂ) (i : Fin n) :
    Gf y a i i = ∑ l, ∑ j, 2 / (y j + y l) * (‖a i j‖ ^ 2 * ‖a i l‖ ^ 2) := by
  simp only [Gf]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro j _
  rw [re_mul_conj_self, norm_mul, Complex.norm_conj, mul_pow]

theorem main_scalar {n : ℕ} (x y : Fin n → ℝ) (a : Fin n → Fin n → ℂ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h1 : ∀ i, ∑ j, ‖a i j‖ ^ 2 = 1) (h2 : ∀ j, ∑ i, ‖a i j‖ ^ 2 = 1)
    (h3 : ∀ i j, 0 < x i → y j = 0 → a i j = 0) :
    ∑ i, ∑ j, (Real.sqrt (x i) - Real.sqrt (y j)) ^ 2 * ‖a i j‖ ^ 2 ≤
      ∑ l, ∑ j, 2 / (y j + y l) *
        ‖(∑ i, (x i : ℂ) * (a i j * (starRingEnd ℂ) (a i l))) -
          (((if j = l then y l else 0 : ℝ)) : ℂ)‖ ^ 2 := by
  rw [rhs_expand x y a hx h1 h3]
  have hdrop : ∑ i, x i ^ 2 * Gf y a i i ≤ ∑ i, ∑ k, x i * x k * Gf y a i k := by
    apply Finset.sum_le_sum; intro i _
    have := Finset.single_le_sum (f := fun k => x i * x k * Gf y a i k)
      (fun k _ => Gf_nonneg x y a hx hy h3 i k) (Finset.mem_univ i)
    simpa [sq] using this
  have hper : ∀ i, ∑ j, (Real.sqrt (x i) - Real.sqrt (y j)) ^ 2 * ‖a i j‖ ^ 2 ≤
      x i ^ 2 * Gf y a i i - 2 * x i + ∑ j, y j * ‖a i j‖ ^ 2 := by
    intro i
    rw [Gf_diag]
    exact perI (x i) (hx i) y (fun j => ‖a i j‖ ^ 2) hy (fun j => sq_nonneg _) (h1 i)
      (fun hpos j hj => by simp [h3 i j hpos hj])
  have hyc : ∑ i, ∑ j, y j * ‖a i j‖ ^ 2 = ∑ j, y j := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum, h2 j, mul_one]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [hyc, ← Finset.mul_sum] at hsum
  linarith

end PQ2S

namespace PQ2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

noncomputable def trc (T : H →L[ℂ] H) : ℂ := LinearMap.trace ℂ H (T : H →ₗ[ℂ] H)

lemma bot_eq (T : H →L[ℂ] H) : basisOperatorTrace T = trc T := by
  haveI : Finite (basisIndex ℂ H) :=
    (referenceBasis (F := ℂ) (H := H)).orthonormal.linearIndependent.finite
  letI : Fintype (basisIndex ℂ H) := Fintype.ofFinite _
  unfold basisOperatorTrace trc
  rw [tsum_fintype, LinearMap.trace_eq_sum_inner _
    ((referenceBasis (F := ℂ) (H := H)).toOrthonormalBasis)]
  apply Finset.sum_congr rfl
  intro i _
  simp [basisDiagonal, HilbertBasis.coe_toOrthonormalBasis]

lemma hs_eq (A B : H →L[ℂ] H) :
    hilbertSchmidtInner A B = trc (ContinuousLinearMap.adjoint A * B) := bot_eq _

lemma trc_onb {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    trc T = ∑ i, inner ℂ (b i) (T (b i)) := by
  unfold trc
  rw [LinearMap.trace_eq_sum_inner _ b]
  rfl

/-- rank one `|x⟩⟨y|`. -/
noncomputable def ro (x y : H) : H →L[ℂ] H := (innerSL ℂ y).smulRight x

@[simp] lemma ro_apply (x y w : H) : ro x y w = inner ℂ y w • x := by
  simp [ro]

lemma ext_onb {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) {A B : H →L[ℂ] H}
    (h : ∀ i, A (b i) = B (b i)) : A = B := by
  apply ContinuousLinearMap.ext
  intro w
  rw [← b.sum_repr' w]
  simp only [map_sum, map_smul, h]

noncomputable def sop {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (f : Fin n → ℝ) :
    H →L[ℂ] H :=
  ∑ i, ((f i : ℝ) : ℂ) • ro (b i) (b i)

lemma sop_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (f : Fin n → ℝ) (w : H) :
    sop b f w = ∑ i, ((f i : ℂ) * inner ℂ (b i) w) • b i := by
  simp only [sop, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ro_apply,
    smul_smul]

lemma sop_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (f : Fin n → ℝ) (j : Fin n) :
    sop b f (b j) = (f j : ℂ) • b j := by
  rw [sop_apply]
  simp [b.inner_eq_ite]

lemma sop_nonneg {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ sop b f := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  constructor
  · intro w z
    simp only [ContinuousLinearMap.coe_coe, sop_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [← inner_conj_symm (b i) w]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · intro w
    simp only [sop_apply, sum_inner, inner_smul_left]
    apply Finset.sum_nonneg
    intro i _
    simp only [map_mul, Complex.conj_ofReal]
    rw [mul_assoc]
    apply mul_nonneg
    · exact Complex.zero_le_real.mpr (hf i)
    · rw [Complex.conj_mul']
      exact_mod_cast sq_nonneg ‖inner ℂ (b i) w‖

lemma isSymm_of_nonneg (Y : H →L[ℂ] H) (hY : 0 ≤ Y) : (Y : H →ₗ[ℂ] H).IsSymmetric :=
  ((ContinuousLinearMap.nonneg_iff_isPositive Y).1 hY).isSymmetric

/-- eigenvector basis of a positive operator. -/
noncomputable def eb (Y : H →L[ℂ] H) (hY : 0 ≤ Y) :
    OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  (isSymm_of_nonneg Y hY).eigenvectorBasis rfl

noncomputable def ev (Y : H →L[ℂ] H) (hY : 0 ≤ Y) : Fin (Module.finrank ℂ H) → ℝ :=
  (isSymm_of_nonneg Y hY).eigenvalues rfl

lemma eb_apply (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (i : Fin (Module.finrank ℂ H)) :
    Y (eb Y hY i) = (ev Y hY i : ℂ) • eb Y hY i :=
  (isSymm_of_nonneg Y hY).apply_eigenvectorBasis rfl i

lemma ev_nonneg (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (i : Fin (Module.finrank ℂ H)) :
    0 ≤ ev Y hY i := by
  have h := ((ContinuousLinearMap.nonneg_iff_isPositive Y).1 hY).inner_nonneg_right (eb Y hY i)
  rw [eb_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, (eb Y hY).orthonormal.1 i] at h
  have h2 : (0:ℂ) ≤ (ev Y hY i : ℂ) := by simpa using h
  exact_mod_cast h2

lemma eq_sop (Y : H →L[ℂ] H) (hY : 0 ≤ Y) : Y = sop (eb Y hY) (ev Y hY) :=
  ext_onb (eb Y hY) (fun i => by rw [eb_apply, sop_basis])

lemma sqrt_eq (Y : H →L[ℂ] H) (hY : 0 ≤ Y) :
    CFC.sqrt Y = sop (eb Y hY) (fun i => Real.sqrt (ev Y hY i)) := by
  apply CFC.sqrt_unique
  · apply ext_onb (eb Y hY)
    intro i
    rw [ContinuousLinearMap.mul_apply, sop_basis, map_smul, sop_basis, smul_smul, eb_apply,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (ev_nonneg Y hY i)]
  · exact sop_nonneg _ _ (fun i => Real.sqrt_nonneg _)

lemma sqrt_basis (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (i : Fin (Module.finrank ℂ H)) :
    CFC.sqrt Y (eb Y hY i) = (Real.sqrt (ev Y hY i) : ℂ) • eb Y hY i := by
  rw [sqrt_eq Y hY, sop_basis]


lemma symm_inner (T : H →L[ℂ] H) (hT : 0 ≤ T) (x y : H) :
    inner ℂ (T x) y = inner ℂ x (T y) :=
  isSymm_of_nonneg T hT x y

lemma lhs_formula (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (hilbertSchmidtInner (CFC.sqrt X - CFC.sqrt Y) (CFC.sqrt X - CFC.sqrt Y)).re =
      ∑ i, ∑ j, (Real.sqrt (ev X hX i) - Real.sqrt (ev Y hY j)) ^ 2 *
        ‖inner ℂ (eb Y hY j) (eb X hX i)‖ ^ 2 := by
  rw [hs_eq, trc_onb (eb X hX), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right]
  have h : (inner ℂ ((CFC.sqrt X - CFC.sqrt Y) (eb X hX i))
      ((CFC.sqrt X - CFC.sqrt Y) (eb X hX i))).re =
      ‖(CFC.sqrt X - CFC.sqrt Y) (eb X hX i)‖ ^ 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) ((CFC.sqrt X - CFC.sqrt Y) (eb X hX i))
    exact this
  rw [h, ← (eb Y hY).sum_sq_norm_inner_right]
  apply Finset.sum_congr rfl
  intro j _
  have key : inner ℂ (eb Y hY j) ((CFC.sqrt X - CFC.sqrt Y) (eb X hX i)) =
      ((Real.sqrt (ev X hX i) - Real.sqrt (ev Y hY j) : ℝ) : ℂ) *
        inner ℂ (eb Y hY j) (eb X hX i) := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, sqrt_basis X hX i, inner_smul_right,
      ← symm_inner (CFC.sqrt Y) (CFC.sqrt_nonneg Y), sqrt_basis Y hY j, inner_smul_left,
      Complex.conj_ofReal]
    push_cast; ring
  rw [key, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

section coeff

variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H)

/-- matrix coefficient `⟨b j, Z b l⟩`. -/
noncomputable def cf (Z : H →L[ℂ] H) (j l : Fin n) : ℂ := inner ℂ (b j) (Z (b l))

lemma op_ext {A B : H →L[ℂ] H} (h : ∀ j l, cf b A j l = cf b B j l) : A = B := by
  refine ext_onb b (fun l => ?_)
  rw [← b.sum_repr' (A (b l)), ← b.sum_repr' (B (b l))]
  exact Finset.sum_congr rfl (fun j _ => by rw [show inner ℂ (b j) (A (b l)) =
    inner ℂ (b j) (B (b l)) from h j l])

lemma cf_add (A B : H →L[ℂ] H) (j l : Fin n) : cf b (A + B) j l = cf b A j l + cf b B j l := by
  simp [cf, inner_add_right]

lemma cf_sub (A B : H →L[ℂ] H) (j l : Fin n) : cf b (A - B) j l = cf b A j l - cf b B j l := by
  simp [cf, inner_sub_right]

lemma cf_smul (c : ℂ) (A : H →L[ℂ] H) (j l : Fin n) : cf b (c • A) j l = c * cf b A j l := by
  simp [cf, inner_smul_right]

lemma cf_sum {ι : Type*} (s : Finset ι) (F : ι → H →L[ℂ] H) (j l : Fin n) :
    cf b (∑ k ∈ s, F k) j l = ∑ k ∈ s, cf b (F k) j l := by
  simp [cf, ContinuousLinearMap.sum_apply, inner_sum]

lemma cf_ro (j l j' l' : Fin n) :
    cf b (ro (b j) (b l)) j' l' = if j' = j ∧ l = l' then 1 else 0 := by
  simp only [cf, ro_apply, inner_smul_right, b.inner_eq_ite]
  by_cases h1 : j' = j <;> by_cases h2 : l = l' <;> simp [h1, h2]

/-- HS inner product in coefficients. -/
lemma hs_cf (A B : H →L[ℂ] H) :
    hilbertSchmidtInner A B = ∑ l, ∑ j, star (cf b A j l) * cf b B j l := by
  rw [hs_eq, trc_onb b]
  apply Finset.sum_congr rfl
  intro l _
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right,
    ← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro j _
  simp only [cf]
  rw [← inner_conj_symm (b j) (A (b l))]
  simp

variable (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (y : Fin n → ℝ) (hYb : ∀ i, Y (b i) = (y i : ℂ) • b i)
include hY hYb

lemma cf_omega (Z : H →L[ℂ] H) (j l : Fin n) :
    cf b (omega Y Z) j l = (((y j + y l) / 2 : ℝ) : ℂ) * cf b Z j l := by
  simp only [omega, leftMul, rightMul, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, cf_smul, cf_add]
  simp only [cf, ContinuousLinearMap.mul_apply, hYb, map_smul, inner_smul_right]
  rw [← symm_inner Y hY, hYb, inner_smul_left, Complex.conj_ofReal]
  push_cast; ring

omit hY hYb in
/-- explicit Moore–Penrose inverse of `Ω_Y` in the eigenbasis. -/
noncomputable def Tp : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun Z := ∑ j, ∑ l, (((2 / (y j + y l) : ℝ) : ℂ) * cf b Z j l) • ro (b j) (b l)
  map_add' A B := by
    simp only [cf_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [cf_smul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    congr 1; ring

omit hY hYb in
lemma cf_Tp (Z : H →L[ℂ] H) (j l : Fin n) :
    cf b (Tp b y Z) j l = (((2 / (y j + y l) : ℝ) : ℂ)) * cf b Z j l := by
  simp only [Tp, LinearMap.coe_mk, AddHom.coe_mk, cf_sum, cf_smul, cf_ro, mul_ite, mul_one,
    mul_zero]
  rw [Fintype.sum_eq_single j (fun x hx => Finset.sum_eq_zero (fun x1 _ => by
    rw [if_neg]; exact fun h => hx h.1.symm))]
  rw [Fintype.sum_eq_single l (fun x1 hx1 => by rw [if_neg]; exact fun h => hx1 h.2)]
  simp

omit hY hYb in
lemma q_real (s : ℝ) : s / 2 * (2 / s) * (s / 2) = s / 2 := by
  by_cases h : s = 0
  · simp [h]
  · field_simp

omit hY hYb in
lemma q_real2 (s : ℝ) : 2 / s * (s / 2) * (2 / s) = 2 / s := by
  by_cases h : s = 0
  · simp [h]
  · field_simp

lemma mp_exists : ∃ T', IsMoorePenrose (omega Y) T' := by
  refine ⟨Tp b y, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro Z
    apply op_ext b; intro j l
    simp only [LinearMap.comp_apply, cf_omega b Y hY y hYb, cf_Tp]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, q_real]
  · apply LinearMap.ext; intro Z
    apply op_ext b; intro j l
    simp only [LinearMap.comp_apply, cf_omega b Y hY y hYb, cf_Tp]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, q_real2]
  · intro Z W
    rw [hs_cf b, hs_cf b]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro j _
    simp only [cf_omega b Y hY y hYb, cf_Tp, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  · intro Z W
    rw [hs_cf b, hs_cf b]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro j _
    simp only [cf_omega b Y hY y hYb, cf_Tp, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

lemma omega_hs_symm (A B : H →L[ℂ] H) :
    hilbertSchmidtInner (omega Y A) B = hilbertSchmidtInner A (omega Y B) := by
  rw [hs_cf b, hs_cf b]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro j _
  simp only [cf_omega b Y hY y hYb, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

lemma pinv_spec : IsMoorePenrose (omega Y) (pinv (omega Y)) := by
  have h := mp_exists b Y hY y hYb
  unfold pinv
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma rhs_formula (D : H →L[ℂ] H) (hD : ∀ j l, y j + y l = 0 → cf b D j l = 0) :
    (hilbertSchmidtInner D (pinv (omega Y) D)).re =
      ∑ l, ∑ j, 2 / (y j + y l) * ‖cf b D j l‖ ^ 2 := by
  obtain ⟨h1, -, -, -⟩ := pinv_spec b Y hY y hYb
  set W := Tp b y D with hW
  have hOW : omega Y W = D := by
    apply op_ext b; intro j l
    rw [hW, cf_omega b Y hY y hYb, cf_Tp, ← mul_assoc, ← Complex.ofReal_mul]
    by_cases hs : y j + y l = 0
    · rw [hD j l hs, mul_zero]
    · rw [show (y j + y l) / 2 * (2 / (y j + y l)) = 1 by field_simp]
      simp
  have e1 : hilbertSchmidtInner D (pinv (omega Y) D) = hilbertSchmidtInner W D := by
    have h1' := congrArg (fun L => L W) h1
    simp only [LinearMap.comp_apply] at h1'
    rw [← hOW, omega_hs_symm b Y hY y hYb, h1']
  rw [e1, hs_cf b, Complex.re_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [hW, cf_Tp, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
  norm_cast

end coeff

lemma cf_X (X : H →L[ℂ] H) (hX : 0 ≤ X) {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (j l : Fin n) :
    cf b X j l = ∑ i, (ev X hX i : ℂ) * (inner ℂ (b j) (eb X hX i) *
      (starRingEnd ℂ) (inner ℂ (b l) (eb X hX i))) := by
  conv_lhs => rw [cf, eq_sop X hX, sop_apply, inner_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [inner_smul_right, ← inner_conj_symm (b l) (eb X hX i), Complex.conj_conj]
  ring

theorem prop2 (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hker : ∀ v : H, Y v = 0 → X v = 0) :
    (hilbertSchmidtInner (CFC.sqrt X - CFC.sqrt Y) (CFC.sqrt X - CFC.sqrt Y)).re ≤
      (hilbertSchmidtInner (X - Y) (pinv (omega Y) (X - Y))).re := by
  have hYb : ∀ i, Y (eb Y hY i) = (ev Y hY i : ℂ) • eb Y hY i := eb_apply Y hY
  have hD : ∀ j l, ev Y hY j + ev Y hY l = 0 → cf (eb Y hY) (X - Y) j l = 0 := by
    intro j l hs
    have hyl : ev Y hY l = 0 := by
      have := ev_nonneg Y hY j; have := ev_nonneg Y hY l; linarith
    have hYv : Y (eb Y hY l) = 0 := by rw [hYb, hyl]; simp
    have hXv : X (eb Y hY l) = 0 := hker _ hYv
    simp [cf, hXv, hYv]
  rw [lhs_formula X Y hX hY, rhs_formula (eb Y hY) Y hY (ev Y hY) hYb (X - Y) hD]
  have hcf : ∀ j l, cf (eb Y hY) (X - Y) j l =
      (∑ i, (ev X hX i : ℂ) * (inner ℂ (eb Y hY j) (eb X hX i) *
        (starRingEnd ℂ) (inner ℂ (eb Y hY l) (eb X hX i)))) -
        (((if j = l then ev Y hY l else 0 : ℝ)) : ℂ) := by
    intro j l
    rw [cf_sub, cf_X X hX]
    congr 1
    rw [cf, hYb, inner_smul_right, (eb Y hY).inner_eq_ite]
    split_ifs <;> simp
  simp only [hcf]
  apply PQ2S.main_scalar (ev X hX) (ev Y hY) (fun i j => inner ℂ (eb Y hY j) (eb X hX i))
    (ev_nonneg X hX) (ev_nonneg Y hY)
  · intro i
    rw [(eb Y hY).sum_sq_norm_inner_right, (eb X hX).orthonormal.1 i, one_pow]
  · intro j
    rw [(eb X hX).sum_sq_norm_inner_left, (eb Y hY).orthonormal.1 j, one_pow]
  · intro i j hxi hyj
    have hYv : Y (eb Y hY j) = 0 := by rw [hYb, hyj]; simp
    have hXv : X (eb Y hY j) = 0 := hker _ hYv
    have h := symm_inner X hX (eb Y hY j) (eb X hX i)
    rw [hXv, eb_apply X hX i, inner_zero_left, inner_smul_right] at h
    have hx0 : (ev X hX i : ℂ) ≠ 0 := by exact_mod_cast hxi.ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hx0

end PQ2

/-- Lee–Lami, arXiv:2609.28440v1, Proposition 2 (Hellinger–χ² inequality), p. 3: for positive
`X, Y` on a finite-dimensional complex Hilbert space with `ker Y ⊆ ker X`,
`‖X^{1/2} − Y^{1/2}‖₂² ≤ ⟨X − Y, Ω_Y^{-1}(X − Y)⟩`, `Ω_Y = (L_Y + R_Y)/2`, the inverse taken on
the range (Moore–Penrose), `⟨X, Y⟩ = Tr X†Y`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hker : ∀ v : H, Y v = 0 → X v = 0) :
    (hilbertSchmidtInner (CFC.sqrt X - CFC.sqrt Y) (CFC.sqrt X - CFC.sqrt Y)).re ≤
      (hilbertSchmidtInner (X - Y) (pinv (omega Y) (X - Y))).re :=
  PQ2.prop2 X Y hX hY hker
