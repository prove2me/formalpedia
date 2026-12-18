-- Prove2me | solution 1 for TolProdTest.theorem_3_8_statistical
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:18:59.28923+00:00
-- url     : https://prove2.me/submissions/a61ab3ec-3e20-48f6-a18f-6516403e0b27
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod
import Definitions.hex_0b.hex_69.Def_TolProdTest_idealAccept
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk
import Theorems.hex_10.hex_cc.Thm_TolProdTest_lemma_3_7

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open TolProdTest

section StatAuxSec
open MeasureTheory ProbabilityTheory Real

namespace StatAux

lemma hoeff_bern (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * exp (t * (0 - p)) + p * exp (t * (1 - p)) ≤ exp (t ^ 2 / 8) := by
  set μ : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac (0:ℝ) +
    ENNReal.ofReal p • Measure.dirac (1:ℝ) with hμ
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp only [hμ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]; simp
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = (1 - p) * f 0 + p * f 1 := by
    intro f
    rw [hμ, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - p), ENNReal.toReal_ofReal hp0]
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  set X : ℝ → ℝ := fun x => max 0 (min x 1) - p with hXdef
  have hX : ∀ᵐ x ∂μ, X x ∈ Set.Icc (-p) (1 - p) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    simp only [X, Set.mem_Icc]
    constructor
    · have := le_max_left 0 (min x 1); linarith
    · have : max 0 (min x 1) ≤ 1 := max_le (by norm_num) (min_le_right _ _)
      linarith
  have hm : AEMeasurable X μ := by
    apply Measurable.aemeasurable
    exact (measurable_const.max (measurable_id.min measurable_const)).sub measurable_const
  have hc : μ[X] = 0 := by
    rw [hint]; simp [X]; ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hX hc).mgf_le t
  rw [mgf, hint] at h
  simp only [X, max_eq_right (show (0:ℝ) ≤ min 0 1 by norm_num), min_eq_left (show (0:ℝ) ≤ 1 by norm_num),
    min_self, max_eq_right (show (0:ℝ) ≤ 1 by norm_num)] at h
  have hn : ((‖(1 - p) - (-p)‖₊ : NNReal) : ℝ) = 1 := by
    rw [show (1 - p) - (-p) = (1:ℝ) by ring]; simp
  convert h using 2
  · simp
  · push_cast [hn]; ring


lemma E2 (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : (1 - x) ^ 2 / 2 ≤ x - 1 - log x := by
  let f : ℝ → ℝ := fun y => y - 1 - log y - (1 - y) ^ 2 / 2
  have hd : ∀ y ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (1 - y⁻¹ + 2 * (1 - y) / 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2 / 2) (-(2 * (1 - y)) / 2) y := by
      have := ((hasDerivAt_id y).const_sub 1).pow 2
      simpa using this.div_const 2
    have h2 : HasDerivAt (fun y : ℝ => y - 1 - log y) (1 - y⁻¹) y :=
      ((hasDerivAt_id y).sub_const 1).sub (hasDerivAt_log hy.1.ne')
    exact (h2.sub h1).congr_deriv (by ring)
  have hanti : AntitoneOn f (Set.Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
    · apply ContinuousOn.sub
      · apply ContinuousOn.sub (by fun_prop)
        exact Real.continuousOn_log.mono (fun y hy => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hy.1])
      · fun_prop
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd y ⟨by linarith [hy.1], hy.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 : 0 < y := by linarith [hy.1]
      rw [(hd y ⟨hy0, hy.2⟩).deriv]
      have : y⁻¹ ≥ 1 := by rw [ge_iff_le, one_le_inv₀ hy0]; exact hy.2.le
      nlinarith [mul_inv_cancel₀ hy0.ne', hy.2]
  have := hanti ⟨le_refl x, hx1⟩ ⟨hx1, le_refl 1⟩ hx1
  simp only [f, log_one] at this
  nlinarith

lemma E1 (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : (1 - x) ^ 2 / 2 ≤ 1 - x + x * log x := by
  let f : ℝ → ℝ := fun y => 1 - y + y * log y - (1 - y) ^ 2 / 2
  have hd : ∀ y ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (log y + 1 - y) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2 / 2) (-(2 * (1 - y)) / 2) y := by
      have := ((hasDerivAt_id y).const_sub 1).pow 2
      simpa using this.div_const 2
    have h3 : HasDerivAt (fun y : ℝ => y * log y) (1 * log y + y * y⁻¹) y :=
      (hasDerivAt_id y).mul (hasDerivAt_log hy.1.ne')
    have h2 : HasDerivAt (fun y : ℝ => 1 - y + y * log y) (-1 + (1 * log y + y * y⁻¹)) y :=
      ((hasDerivAt_id y).const_sub 1).add h3
    exact (h2.sub h1).congr_deriv (by rw [mul_inv_cancel₀ hy.1.ne']; ring)
  have hanti : AntitoneOn f (Set.Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
    · apply ContinuousOn.sub _ (by fun_prop)
      apply ContinuousOn.add (by fun_prop)
      apply ContinuousOn.mul (by fun_prop)
      exact Real.continuousOn_log.mono (fun y hy => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hy.1])
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd y ⟨by linarith [hy.1], hy.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 : 0 < y := by linarith [hy.1]
      rw [(hd y ⟨hy0, hy.2⟩).deriv]
      linarith [Real.log_le_sub_one_of_pos hy0]
  have := hanti ⟨le_refl x, hx1⟩ ⟨hx1, le_refl 1⟩ hx1
  simp only [f, log_one] at this
  nlinarith


/-- Hoeffding in multiplicative form. -/
lemma hoeff_mul (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - p + p * exp t ≤ exp (t * p + t ^ 2 / 8) := by
  have h := hoeff_bern p t hp0 hp1
  have he : 0 < exp (t * p) := exp_pos _
  have e1 : exp (t * p) * exp (t * (0 - p)) = 1 := by
    rw [← exp_add]; ring_nf; simp
  have e2 : exp (t * p) * exp (t * (1 - p)) = exp t := by
    rw [← exp_add]; ring_nf
  have : (1 - p + p * exp t) = exp (t * p) * ((1 - p) * exp (t * (0 - p)) + p * exp (t * (1 - p))) := by
    calc 1 - p + p * exp t = (1 - p) * (exp (t * p) * exp (t * (0 - p))) +
          p * (exp (t * p) * exp (t * (1 - p))) := by rw [e1, e2]; ring
      _ = _ := by ring
  rw [this, exp_add]
  exact mul_le_mul_of_nonneg_left h he.le

variable {T : ℕ}

noncomputable def wt (p : ℝ) (s : Fin T → Bool) : ℝ := ∏ j, if s j then p else 1 - p

def cnt (s : Fin T → Bool) : ℕ := (Finset.univ.filter fun j => s j = true).card

noncomputable def Btail (T : ℕ) (thr p : ℝ) : ℝ :=
  ∑ s : Fin T → Bool, if thr ≤ (cnt s : ℝ) then wt p s else 0

lemma wt_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Fin T → Bool) : 0 ≤ wt p s :=
  Finset.prod_nonneg (fun j _ => by split_ifs <;> linarith)

lemma mgf_sum (p μ : ℝ) : ∑ s : Fin T → Bool, wt p s * exp (μ * cnt s) = (1 - p + p * exp μ) ^ T := by
  have h1 : ∀ s : Fin T → Bool, wt p s * exp (μ * cnt s) =
      ∏ j, (if s j then p * exp μ else 1 - p) := by
    intro s
    have : exp (μ * cnt s) = ∏ j, (if s j then exp μ else 1) := by
      rw [cnt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, exp_sum]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    rw [this, wt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs <;> ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun (j : Fin T) (b : Bool) => if b then p * exp μ else 1 - p)]
  simp [Fintype.sum_bool]; ring

lemma sum_wt (p : ℝ) : ∑ s : Fin T → Bool, wt p s = 1 := by
  have := mgf_sum (T := T) p 0
  simpa using this

lemma upper_tail (p thr lam : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ lam) :
    Btail T thr p ≤ exp (-(lam * thr)) * (1 - p + p * exp lam) ^ T := by
  rw [← mgf_sum, Finset.mul_sum, Btail]
  refine Finset.sum_le_sum (fun s _ => ?_)
  have hw := wt_nonneg p hp0 hp1 s
  split_ifs with h
  · rw [mul_comm, mul_assoc, ← exp_add]
    have : 1 ≤ exp (lam * cnt s + -(lam * thr)) := by
      rw [← exp_zero]; apply exp_le_exp.mpr; nlinarith
    nlinarith
  · positivity

lemma lower_tail (p thr lam : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ lam) :
    1 - Btail T thr p ≤ exp (lam * thr) * (1 - p + p * exp (-lam)) ^ T := by
  rw [← mgf_sum, Finset.mul_sum, Btail, ← sum_wt (T := T) p, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  have hw := wt_nonneg p hp0 hp1 s
  split_ifs with h
  · simp only [sub_self]; positivity
  · rw [sub_zero, mul_comm, mul_assoc, ← exp_add]
    have : 1 ≤ exp (-lam * cnt s + lam * thr) := by
      rw [← exp_zero]; apply exp_le_exp.mpr; push_neg at h; nlinarith
    nlinarith


lemma pow_le_exp (u v : ℝ) (T : ℕ) (hu : 0 ≤ u) (huv : u ≤ exp v) : u ^ T ≤ exp (T * v) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hu huv T

section cases
variable (pY pN δ : ℝ) (T : ℕ) (hpN : 0 < pN) (hNY : pN < pY) (hpY : pY ≤ 1)
include hpN hNY hpY

lemma yesA (key : exp (-(T * (pY - pN) ^ 2 / 2)) ≤ δ / 4) (p : ℝ) (hp : pY ≤ p) (hp1 : p ≤ 1) :
    1 - δ / 4 ≤ Btail T (T * ((pY + pN) / 2)) p := by
  have hp0 : 0 ≤ p := by linarith
  set lam := 2 * (pY - pN) with hlam
  have hl0 : 0 ≤ lam := by rw [hlam]; linarith
  have h1 := lower_tail (T := T) p (T * ((pY + pN) / 2)) lam hp0 hp1 hl0
  have hb : 1 - p + p * exp (-lam) ≤ exp (-lam * pY + (-lam) ^ 2 / 8) := by
    have := hoeff_mul pY (-lam) (by linarith) hpY
    have he : exp (-lam) ≤ 1 := by rw [exp_le_one_iff]; linarith
    nlinarith
  have hnn : 0 ≤ 1 - p + p * exp (-lam) := by nlinarith [exp_pos (-lam)]
  have h2 := pow_le_exp _ _ T hnn hb
  have h3 : exp (lam * (T * ((pY + pN) / 2))) * exp (T * (-lam * pY + (-lam) ^ 2 / 8)) =
      exp (-(T * (pY - pN) ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; rw [hlam]; ring
  have := mul_le_mul_of_nonneg_left h2 (exp_pos (lam * (T * ((pY + pN) / 2)))).le
  linarith

lemma noA (key : exp (-(T * (pY - pN) ^ 2 / 2)) ≤ δ / 4) (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ pN) :
    Btail T (T * ((pY + pN) / 2)) p ≤ δ / 4 := by
  have hp1 : p ≤ 1 := by linarith
  set lam := 2 * (pY - pN) with hlam
  have hl0 : 0 ≤ lam := by rw [hlam]; linarith
  have h1 := upper_tail (T := T) p (T * ((pY + pN) / 2)) lam hp0 hp1 hl0
  have hb : 1 - p + p * exp lam ≤ exp (lam * pN + lam ^ 2 / 8) := by
    have := hoeff_mul pN lam hpN.le (by linarith)
    have he : 1 ≤ exp lam := by rw [one_le_exp_iff]; exact hl0
    nlinarith
  have hnn : 0 ≤ 1 - p + p * exp lam := by nlinarith [exp_pos lam]
  have h2 := pow_le_exp _ _ T hnn hb
  have h3 : exp (-(lam * (T * ((pY + pN) / 2)))) * exp (T * (lam * pN + lam ^ 2 / 8)) =
      exp (-(T * (pY - pN) ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; rw [hlam]; ring
  have := mul_le_mul_of_nonneg_left h2 (exp_pos (-(lam * (T * ((pY + pN) / 2))))).le
  linarith

lemma yesB (key : exp (-(T * (pY - pN) ^ 2 / (8 * pY))) ≤ δ / 4) (p : ℝ) (hp : pY ≤ p)
    (hp1 : p ≤ 1) : 1 - δ / 4 ≤ Btail T (T * ((pY + pN) / 2)) p := by
  have hp0 : 0 ≤ p := by linarith
  set c := (pY + pN) / 2 with hc
  have hc0 : 0 < c := by linarith
  have hY0 : 0 < pY := by linarith
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  set lam := log (pY / c) with hlam
  have hl0 : 0 ≤ lam := log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
  have hel : exp (-lam) = c / pY := by
    rw [exp_neg, hlam, exp_log (by positivity)]; field_simp
  have h1 := lower_tail (T := T) p (T * c) lam hp0 hp1 hl0
  have hb : 1 - p + p * exp (-lam) ≤ exp (c - pY) := by
    rw [hel]
    have h4 : 1 - p + p * (c / pY) ≤ 1 - pY + pY * (c / pY) := by
      have : c / pY ≤ 1 := by rw [div_le_one hY0]; linarith
      nlinarith
    have h5 : 1 - pY + pY * (c / pY) = (c - pY) + 1 := by field_simp; ring
    linarith [add_one_le_exp (c - pY)]
  have hnn : 0 ≤ 1 - p + p * exp (-lam) := by nlinarith [exp_pos (-lam)]
  have h2 := pow_le_exp _ _ T hnn hb
  have hE := E1 (c / pY) (by positivity) (by rw [div_le_one hY0]; linarith)
  have hlog : log (c / pY) = -lam := by rw [hlam, ← log_inv, inv_div]
  have hent : (pY - pN) ^ 2 / (8 * pY) ≤ pY - c - c * lam := by
    have h6 : pY * ((1 - c / pY) ^ 2 / 2) ≤ pY * (1 - c / pY + c / pY * log (c / pY)) :=
      mul_le_mul_of_nonneg_left hE hY0.le
    have h7 : pY * ((1 - c / pY) ^ 2 / 2) = (pY - pN) ^ 2 / (8 * pY) := by
      rw [hc]; field_simp; ring
    have h8 : pY * (1 - c / pY + c / pY * log (c / pY)) = pY - c - c * lam := by
      rw [hlog]; field_simp; ring
    linarith
  have h3 : exp (lam * (T * c)) * exp (T * (c - pY)) = exp (-(T * (pY - c - c * lam))) := by
    rw [← exp_add]; congr 1; ring
  have h9 : exp (-(T * (pY - c - c * lam))) ≤ exp (-(T * (pY - pN) ^ 2 / (8 * pY))) := by
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hent hT0
    rw [mul_div_assoc]; linarith
  have := mul_le_mul_of_nonneg_left h2 (exp_pos (lam * (T * c))).le
  linarith

lemma noB (key : exp (-(T * (pY - pN) ^ 2 / (8 * pY))) ≤ δ / 4) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : p ≤ pN) : Btail T (T * ((pY + pN) / 2)) p ≤ δ / 4 := by
  have hp1 : p ≤ 1 := by linarith
  set c := (pY + pN) / 2 with hc
  have hc0 : 0 < c := by linarith
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  set lam := log (c / pN) with hlam
  have hl0 : 0 ≤ lam := log_nonneg (by rw [le_div_iff₀ hpN]; linarith)
  have hel : exp lam = c / pN := by rw [hlam, exp_log (by positivity)]
  have h1 := upper_tail (T := T) p (T * c) lam hp0 hp1 hl0
  have hb : 1 - p + p * exp lam ≤ exp (c - pN) := by
    rw [hel]
    have h4 : 1 - p + p * (c / pN) ≤ 1 - pN + pN * (c / pN) := by
      have : 1 ≤ c / pN := by rw [le_div_iff₀ hpN]; linarith
      nlinarith
    have h5 : 1 - pN + pN * (c / pN) = (c - pN) + 1 := by field_simp; ring
    linarith [add_one_le_exp (c - pN)]
  have hnn : 0 ≤ 1 - p + p * exp lam := by nlinarith [exp_pos lam]
  have h2 := pow_le_exp _ _ T hnn hb
  have hE := E2 (pN / c) (by positivity) (by rw [div_le_one hc0]; linarith)
  have hlog : log (pN / c) = -lam := by rw [hlam, ← log_inv, inv_div]
  have hent : (pY - pN) ^ 2 / (8 * pY) ≤ c * lam - c + pN := by
    have h6 : c * ((1 - pN / c) ^ 2 / 2) ≤ c * (pN / c - 1 - log (pN / c)) :=
      mul_le_mul_of_nonneg_left hE hc0.le
    have h7 : c * ((1 - pN / c) ^ 2 / 2) = (pY - pN) ^ 2 / (8 * c) := by
      have hcd : c - pN = (pY - pN) / 2 := by rw [hc]; ring
      have : c * ((1 - pN / c) ^ 2 / 2) = (c - pN) ^ 2 / (2 * c) := by
        field_simp
      rw [this, hcd]; field_simp; ring
    have h8 : c * (pN / c - 1 - log (pN / c)) = c * lam - c + pN := by
      rw [hlog]; field_simp; ring
    have h10 : (pY - pN) ^ 2 / (8 * pY) ≤ (pY - pN) ^ 2 / (8 * c) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
    linarith
  have h3 : exp (-(lam * (T * c))) * exp (T * (c - pN)) = exp (-(T * (c * lam - c + pN))) := by
    rw [← exp_add]; congr 1; ring
  have h9 : exp (-(T * (c * lam - c + pN))) ≤ exp (-(T * (pY - pN) ^ 2 / (8 * pY))) := by
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hent hT0
    rw [mul_div_assoc]; linarith
  have := mul_le_mul_of_nonneg_left h2 (exp_pos (-(lam * (T * c)))).le
  linarith

end cases

lemma stat_core (pY pN δ : ℝ) (T : ℕ) (hpN : 0 < pN) (hNY : pN < pY) (hpY : pY ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hT : min 2 (8 * pY) / (pY - pN) ^ 2 * log (4 / δ) ≤ T) :
    (∀ p, pY ≤ p → p ≤ 1 → 1 - δ / 4 ≤ Btail T (T * ((pY + pN) / 2)) p) ∧
    (∀ p, 0 ≤ p → p ≤ pN → Btail T (T * ((pY + pN) / 2)) p ≤ δ / 4) := by
  have hΔ0 : 0 < pY - pN := by linarith
  have hL0 : 0 < log (4 / δ) := log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hexpL : exp (-log (4 / δ)) = δ / 4 := by
    rw [exp_neg, exp_log (by positivity)]; field_simp
  by_cases hA : 2 ≤ 8 * pY
  · rw [min_eq_left hA] at hT
    have hTL : log (4 / δ) ≤ T * (pY - pN) ^ 2 / 2 := by
      have := hT; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this; linarith
    have key : exp (-(T * (pY - pN) ^ 2 / 2)) ≤ δ / 4 := by
      rw [← hexpL]; exact exp_le_exp.mpr (by linarith)
    exact ⟨yesA pY pN δ T hpN hNY hpY key, noA pY pN δ T hpN hNY hpY key⟩
  · push_neg at hA
    rw [min_eq_right hA.le] at hT
    have hY0 : 0 < pY := by linarith
    have hTL : log (4 / δ) ≤ T * (pY - pN) ^ 2 / (8 * pY) := by
      have := hT
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
      rw [le_div_iff₀ (by positivity)]; linarith
    have key : exp (-(T * (pY - pN) ^ 2 / (8 * pY))) ≤ δ / 4 := by
      rw [← hexpL]; exact exp_le_exp.mpr (by linarith)
    exact ⟨yesB pY pN δ T hpN hNY hpY key, noB pY pN δ T hpN hNY hpY key⟩

end StatAux

end StatAuxSec

namespace Claim21Aux

/-- Rectangular tensor power `A^{⊗k}`. -/
def tp {α β : Type} (A : Matrix α β ℂ) (k : ℕ) : Matrix (Fin k → α) (Fin k → β) ℂ :=
  fun x y => ∏ j, A (x j) (y j)

lemma tp_mul {α β γ : Type} [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (k : ℕ) : tp (A * B) k = tp A k * tp B k := by
  ext x z
  simp only [tp, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma tp_conjTranspose {α β : Type} (A : Matrix α β ℂ) (k : ℕ) : tp Aᴴ k = (tp A k)ᴴ := by
  ext x y
  simp [tp, Matrix.conjTranspose_apply, star_prod]

lemma tensorPow_psd {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (k : ℕ) : (ShadowTomography.UpperBound.tensorPow ρ k).PosSemidef := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ
  let B : Matrix (Fin m) ι ℂ := Matrix.of fun i x => star (v i x)
  have hB : ρ = Bᴴ * B := by
    rw [hv]; ext x y
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, B,
      Matrix.of_apply, Pi.star_apply, star_star]
  have : ShadowTomography.UpperBound.tensorPow ρ k = (tp B k)ᴴ * tp B k := by
    rw [← tp_conjTranspose, ← tp_mul, ← hB]; rfl
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable {S : Type} [Fintype S] [DecidableEq S] {d k : ℕ}

/-- The basis map of `regPermOp τ`: copy `j` of site `i` receives copy `(τ i)⁻¹ j`. -/
def pf (τ : S → Equiv.Perm (Fin k)) (y : Fin k → S → Fin d) : Fin k → S → Fin d :=
  fun j i => y ((τ i).symm j) i

omit [Fintype S] [DecidableEq S] in
lemma regPermOp_eq [Fintype S] [DecidableEq S] (τ : S → Equiv.Perm (Fin k)) :
    regPermOp d τ = Matrix.of (fun x y => if x = pf τ y then (1 : ℂ) else 0) := rfl

omit [Fintype S] [DecidableEq S] in
lemma pf_mul (τ σ : S → Equiv.Perm (Fin k)) (z : Fin k → S → Fin d) :
    pf τ (pf σ z) = pf (τ * σ) z := by
  funext j i
  simp [pf, Equiv.Perm.mul_def]

omit [Fintype S] [DecidableEq S] in
lemma pf_one (z : Fin k → S → Fin d) : pf (1 : S → Equiv.Perm (Fin k)) z = z := by
  funext j i; rfl

omit [Fintype S] [DecidableEq S] in
lemma pf_inv_pf (τ : S → Equiv.Perm (Fin k)) (y : Fin k → S → Fin d) : pf τ⁻¹ (pf τ y) = y := by
  rw [pf_mul, inv_mul_cancel, pf_one]

omit [Fintype S] [DecidableEq S] in
lemma pf_pf_inv (τ : S → Equiv.Perm (Fin k)) (y : Fin k → S → Fin d) : pf τ (pf τ⁻¹ y) = y := by
  rw [pf_mul, mul_inv_cancel, pf_one]

lemma regPermOp_mul (τ σ : S → Equiv.Perm (Fin k)) :
    regPermOp d τ * regPermOp d σ = regPermOp d (τ * σ) := by
  ext x z
  rw [regPermOp_eq, regPermOp_eq, regPermOp_eq]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (pf σ z)]
  · simp [pf_mul]
  · intro y _ hy; simp [hy]
  · simp

lemma regPermOp_conjTranspose (τ : S → Equiv.Perm (Fin k)) :
    (regPermOp d τ)ᴴ = regPermOp d τ⁻¹ := by
  ext x y
  rw [regPermOp_eq, regPermOp_eq]
  simp only [conjTranspose_apply, of_apply]
  have hiff : (y = pf τ x) ↔ (x = pf τ⁻¹ y) := by
    constructor
    · rintro rfl; rw [pf_inv_pf]
    · rintro rfl; rw [pf_pf_inv]
  by_cases h : x = pf τ⁻¹ y
  · rw [if_pos (hiff.2 h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, star_zero]

/-- `v^{⊗k}`. -/
def wv {X : Type} (v : X → ℂ) (k : ℕ) : (Fin k → X) → ℂ := fun x => ∏ j, v (x j)

lemma regPermOp_mulVec_prod (τ : S → Equiv.Perm (Fin k)) (π : S → Fin d → ℂ) :
    regPermOp d τ *ᵥ wv (prodVec π) k = wv (prodVec π) k := by
  funext x
  rw [regPermOp_eq]
  simp only [mulVec, dotProduct, of_apply]
  rw [Finset.sum_eq_single (pf τ⁻¹ x)]
  · rw [pf_pf_inv, if_pos rfl, one_mul]
    simp only [wv, prodVec, pf]
    rw [Finset.prod_comm]
    conv_rhs => rw [Finset.prod_comm]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact Equiv.prod_comp ((τ⁻¹ i).symm) (fun j => π i (x j i))
  · intro y _ hy
    have : x ≠ pf τ y := by
      intro h; apply hy; rw [h, pf_inv_pf]
    simp [this]
  · simp

lemma qk_eq : qk S d k = ((k.factorial : ℂ) ^ Fintype.card S)⁻¹ •
    ∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ := by
  simp [qk, symProjBlocks, symProjOn]

lemma card_perms : (Fintype.card (S → Equiv.Perm (Fin k)) : ℂ) = (k.factorial : ℂ) ^ Fintype.card S := by
  simp [Fintype.card_perm]

lemma sum_mul_sum : (∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ) *
    (∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ) =
    (Fintype.card (S → Equiv.Perm (Fin k)) : ℂ) • ∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, regPermOp_mul]
  have : ∀ σ : S → Equiv.Perm (Fin k), ∑ τ, regPermOp d (σ * τ) = ∑ τ, regPermOp d τ := by
    intro σ
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]

omit [DecidableEq S] in
lemma fact_ne : ((k.factorial : ℂ) ^ Fintype.card S) ≠ 0 := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  exact pow_ne_zero _ this

lemma qk_idem : qk S d k * qk S d k = qk S d k := by
  rw [qk_eq, Matrix.smul_mul, Matrix.mul_smul, sum_mul_sum, card_perms, smul_smul, smul_smul]
  congr 1
  field_simp [fact_ne (S := S) (k := k)]

lemma qk_herm : (qk S d k)ᴴ = qk S d k := by
  rw [qk_eq, conjTranspose_smul, conjTranspose_sum]
  simp_rw [regPermOp_conjTranspose]
  congr 1
  · simp [star_inv₀]
  · exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun τ => rfl)

end Claim21Aux

namespace StatMat
open Claim21Aux

variable {X : Type} [Fintype X] [DecidableEq X]

lemma trace_tensorPow (ρ : Matrix X X ℂ) (k : ℕ) :
    (ShadowTomography.UpperBound.tensorPow ρ k).trace = ρ.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag, ShadowTomography.UpperBound.tensorPow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : X) => ρ a a)]
  simp

lemma trace_herm_idem_nonneg (P σ : Matrix X X ℂ) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hσ : σ.PosSemidef) : 0 ≤ (P * σ).trace.re := by
  have h1 : (P * σ).trace = (Pᴴ * σ * P).trace := by
    rw [hPh, Matrix.trace_mul_comm (P * σ) P, ← Matrix.mul_assoc, hPP]
  have h2 := (hσ.conjTranspose_mul_mul_same P).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

lemma trace_herm_real (P σ : Matrix X X ℂ) (hPh : Pᴴ = P) (hσ : σᴴ = σ) :
    (P * σ).trace = (((P * σ).trace.re : ℝ) : ℂ) := by
  have : star (P * σ).trace = (P * σ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hPh, hσ, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp this).symm


def blockEquiv (T k : ℕ) (Y : Type) : (Fin (T * k) → Y) ≃ (Fin T → Fin k → Y) :=
  (finProdFinEquiv.arrowCongr (Equiv.refl Y)).symm.trans (Equiv.curry (Fin T) (Fin k) Y)

lemma blockEquiv_apply (T k : ℕ) {Y : Type} (x : Fin (T * k) → Y) :
    blockEquiv T k Y x = fun j => trialBlock x j := by
  funext j l; simp [blockEquiv, trialBlock, Equiv.arrowCongr_apply]

lemma tensorPow_block (ρ : Matrix X X ℂ) (T k : ℕ) (x y : Fin (T * k) → X) :
    ShadowTomography.UpperBound.tensorPow ρ (T * k) x y =
      ∏ j, ShadowTomography.UpperBound.tensorPow ρ k (trialBlock x j) (trialBlock y j) := by
  simp only [ShadowTomography.UpperBound.tensorPow, trialBlock]
  rw [← Fintype.prod_equiv finProdFinEquiv (fun p => ρ (x (finProdFinEquiv p)) (y (finProdFinEquiv p)))
    (fun t => ρ (x t) (y t)) (fun p => rfl), Fintype.prod_prod_type]

lemma sum_block {T k : ℕ} (F : (Fin T → Fin k → X) → (Fin T → Fin k → X) → ℂ) :
    ∑ x : Fin (T * k) → X, ∑ y : Fin (T * k) → X,
      F (fun j => trialBlock x j) (fun j => trialBlock y j) = ∑ U, ∑ V, F U V := by
  calc ∑ x : Fin (T * k) → X, ∑ y : Fin (T * k) → X,
      F (fun j => trialBlock x j) (fun j => trialBlock y j)
      = ∑ x : Fin (T * k) → X, ∑ V, F (fun j => trialBlock x j) V :=
        Fintype.sum_congr _ _ (fun x => Fintype.sum_equiv (blockEquiv T k X) _ _
          (fun y => by rw [blockEquiv_apply]))
    _ = ∑ U, ∑ V, F U V :=
        Fintype.sum_equiv (blockEquiv T k X) _ _ (fun x => by rw [blockEquiv_apply])

lemma sum_prod_pair {T k : ℕ} (G : Fin T → (Fin k → X) → (Fin k → X) → ℂ) :
    ∑ U : Fin T → Fin k → X, ∑ V : Fin T → Fin k → X, ∏ j, G j (U j) (V j) =
      ∏ j, ∑ u, ∑ v, G j u v := by
  have h1 : ∀ U : Fin T → Fin k → X, ∑ V : Fin T → Fin k → X, ∏ j, G j (U j) (V j) =
      ∏ j, ∑ v, G j (U j) v := fun U => (Fintype.prod_sum (fun j v => G j (U j) v)).symm
  simp only [h1]
  exact (Fintype.prod_sum (fun j u => ∑ v, G j u v)).symm

noncomputable def Msel (n d k : ℕ) (b : Bool) (u v : Fin k → Fin n → Fin d) : ℂ :=
  (if b then qk (Fin n) d k else 1 - qk (Fin n) d k) u v

lemma thresholdOp_apply {n d : ℕ} (k T : ℕ) (thr : ℝ) (x y : Fin (T * k) → Config n d) :
    thresholdOp n d k T thr x y = ∑ s : Fin T → Bool,
      if thr ≤ ((Finset.univ.filter fun j => s j = true).card : ℝ) then
        ∏ j, Msel n d k (s j) (trialBlock x j) (trialBlock y j) else 0 := rfl

lemma trace_threshold {n d : ℕ} (ρ : Matrix (Config n d) (Config n d) ℂ) (k T : ℕ) (thr : ℝ) :
    (thresholdOp n d k T thr * ShadowTomography.UpperBound.tensorPow ρ (T * k)).trace =
      ∑ s : Fin T → Bool, if thr ≤ ((Finset.univ.filter fun j => s j = true).card : ℝ) then
        ∏ j, (Matrix.of (Msel n d k (s j)) * ShadowTomography.UpperBound.tensorPow ρ k).trace
          else 0 := by
  have h0 : ∀ {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ),
      (A * B).trace = ∑ x, ∑ y, A x y * B y x := by
    intro ι _ A B; simp [Matrix.trace, Matrix.mul_apply]
  rw [h0]
  have h1 : ∀ x y : Fin (T * k) → Config n d,
      thresholdOp n d k T thr x y * ShadowTomography.UpperBound.tensorPow ρ (T * k) y x =
      ∑ s : Fin T → Bool, if thr ≤ ((Finset.univ.filter fun j => s j = true).card : ℝ) then
        ∏ j, (Msel n d k (s j) (trialBlock x j) (trialBlock y j) *
          ShadowTomography.UpperBound.tensorPow ρ k (trialBlock y j) (trialBlock x j)) else 0 := by
    intro x y
    rw [thresholdOp_apply, Finset.sum_mul, tensorPow_block]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs
    · exact (Finset.prod_mul_distrib).symm
    · exact zero_mul _
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h1 x y))]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs with h
  · calc ∑ x : Fin (T * k) → Config n d, ∑ y : Fin (T * k) → Config n d,
          ∏ j, (Msel n d k (s j) (trialBlock x j) (trialBlock y j) *
            ShadowTomography.UpperBound.tensorPow ρ k (trialBlock y j) (trialBlock x j))
        = ∑ U : Fin T → Fin k → Config n d, ∑ V : Fin T → Fin k → Config n d,
          ∏ j, (Msel n d k (s j) (U j) (V j) *
            ShadowTomography.UpperBound.tensorPow ρ k (V j) (U j)) :=
          sum_block (fun U V => ∏ j, (Msel n d k (s j) (U j) (V j) *
            ShadowTomography.UpperBound.tensorPow ρ k (V j) (U j)))
      _ = ∏ j, ∑ u, ∑ v, (Msel n d k (s j) u v *
            ShadowTomography.UpperBound.tensorPow ρ k v u) :=
          sum_prod_pair (fun j u v => Msel n d k (s j) u v *
            ShadowTomography.UpperBound.tensorPow ρ k v u)
      _ = _ := by
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [h0]; rfl
  · simp

end StatMat


namespace StatMat
open Claim21Aux

lemma qk_bounds {n d : ℕ} (ρ : Matrix (Config n d) (Config n d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (k : ℕ) :
    let w := (qk (Fin n) d k * ShadowTomography.UpperBound.tensorPow ρ k).trace
    w = ((w.re : ℝ) : ℂ) ∧ 0 ≤ w.re ∧ w.re ≤ 1 ∧
      ((1 - qk (Fin n) d k) * ShadowTomography.UpperBound.tensorPow ρ k).trace = 1 - w := by
  intro w
  have hσ := tensorPow_psd ρ hρ.1 k
  have hQh : (qk (Fin n) d k)ᴴ = qk (Fin n) d k := qk_herm
  have hQQ : qk (Fin n) d k * qk (Fin n) d k = qk (Fin n) d k := qk_idem
  have htr : (ShadowTomography.UpperBound.tensorPow ρ k).trace = 1 := by
    rw [trace_tensorPow, hρ.2, one_pow]
  have hP : ((1 - qk (Fin n) d k) * ShadowTomography.UpperBound.tensorPow ρ k).trace = 1 - w := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, htr]
  have hPh : (1 - qk (Fin n) d k)ᴴ = 1 - qk (Fin n) d k := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
  have hPP : (1 - qk (Fin n) d k) * (1 - qk (Fin n) d k) = 1 - qk (Fin n) d k := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ]; simp
  refine ⟨trace_herm_real _ _ hQh hσ.1, trace_herm_idem_nonneg _ _ hQh hQQ hσ, ?_, hP⟩
  have := trace_herm_idem_nonneg _ _ hPh hPP hσ
  rw [hP] at this
  simp at this
  linarith

lemma idealAccept_eq {n d : ℕ} (a b δ : ℝ) (ρ : Matrix (Config n d) (Config n d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) :
    idealAccept n d a b δ ρ = StatAux.Btail (protoT a b δ)
      ((protoT a b δ : ℝ) * (protoPY a b + protoPN a b) / 2) (zk ρ (protoK a b)) := by
  obtain ⟨hw, -, -, hP⟩ := qk_bounds ρ hρ (protoK a b)
  set w := (qk (Fin n) d (protoK a b) *
    ShadowTomography.UpperBound.tensorPow ρ (protoK a b)).trace with hwdef
  have hz : zk ρ (protoK a b) = w.re := rfl
  have hM : ∀ bb : Bool, (Matrix.of (Msel n d (protoK a b) bb) *
      ShadowTomography.UpperBound.tensorPow ρ (protoK a b)).trace =
      if bb then ((zk ρ (protoK a b) : ℝ) : ℂ) else 1 - ((zk ρ (protoK a b) : ℝ) : ℂ) := by
    intro bb
    rw [hz, ← hw]
    cases bb
    · have : Matrix.of (Msel n d (protoK a b) false) = 1 - qk (Fin n) d (protoK a b) := by
        ext u v; simp [Msel]
      rw [this, hP]; simp
    · have : Matrix.of (Msel n d (protoK a b) true) = qk (Fin n) d (protoK a b) := by
        ext u v; simp [Msel]
      rw [this]; simp only [if_true]; exact hwdef.symm
  unfold idealAccept
  rw [trace_threshold]
  simp only [hM]
  unfold StatAux.Btail StatAux.wt StatAux.cnt
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs
  · rw [← Complex.ofReal_re (∏ j, if s j = true then zk ρ (protoK a b) else 1 - zk ρ (protoK a b))]
    congr 1
    push_cast
    refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  · simp

end StatMat

open TolProdTest in
theorem solution (a b δ : ℝ) (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (a ≤ fprod ρ → 1 - δ / 4 ≤ idealAccept n d a b δ ρ) ∧
      (fprod ρ ≤ b → idealAccept n d a b δ ρ ≤ δ / 4) := by
  have h37 := TolProdTest.lemma_3_7 a b hb hab ha hn hd ρ hρ
  have hη : 0 < protoEta a b := by unfold protoEta; linarith
  have hc : protoEta a b ≤ protoC a b := by unfold protoEta protoC; linarith
  have hq : (13:ℝ) ≤ protoQ a b := by
    unfold protoQ; exact_mod_cast le_max_left _ _
  have hR : (1:ℝ) ≤ protoR a b := by
    unfold protoR
    have : 0 < 4 * (protoQ a b : ℝ) / protoEta a b := by positivity
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have hk : 1 ≤ protoK a b := by
    unfold protoK
    apply Nat.one_le_iff_ne_zero.mpr
    apply (Nat.ceil_pos.mpr _).ne'
    have hc0 : 0 < protoC a b := by linarith
    have h1 : 1 < 8 * Real.exp 1 * (protoQ a b : ℝ) * protoC a b / protoEta a b := by
      rw [lt_div_iff₀ hη]
      have he : 1 ≤ Real.exp 1 := by rw [Real.one_le_exp_iff]; norm_num
      have h8 : (104:ℝ) ≤ 8 * Real.exp 1 * (protoQ a b : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h8 hc0.le]
    have := Real.log_pos h1
    positivity
  set k := protoK a b with hkdef
  have hpY : protoPY a b ≤ 1 := by
    unfold protoPY; exact pow_le_one₀ (by linarith) ha
  have hpN : 0 < protoPN a b := by
    unfold protoPN; exact pow_pos (by linarith) _
  have hNY : protoPN a b < protoPY a b := by
    unfold protoPN protoPY
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hT : min 2 (8 * protoPY a b) / (protoPY a b - protoPN a b) ^ 2 * Real.log (4 / δ) ≤
      (protoT a b δ : ℝ) := Nat.le_ceil _
  have core := StatAux.stat_core (protoPY a b) (protoPN a b) δ (protoT a b δ) hpN hNY hpY hδ hδ2 hT
  obtain ⟨-, hz0, hz1, -⟩ := StatMat.qk_bounds ρ hρ k
  have hzre : zk ρ k = (qk (Fin n) d k * ShadowTomography.UpperBound.tensorPow ρ k).trace.re := rfl
  rw [StatMat.idealAccept_eq a b δ ρ hρ, mul_div_assoc]
  constructor
  · intro h
    exact core.1 _ (h37.1 h) (by rw [hzre]; exact hz1)
  · intro h
    exact core.2 _ (by rw [hzre]; exact hz0) (h37.2 h)
