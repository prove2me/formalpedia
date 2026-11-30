-- Prove2me | solution 1 for MulticolourRamsey.density_boost_budget
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:28:16.259935+00:00
-- url     : https://prove2.me/submissions/01f9406d-4331-4f52-97a3-7ff4f7a17719

import Mathlib

/-!
The density-boost estimates in §4, Lemmas 4.3 and 4.6, of
Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
"Upper bounds for multicolour Ramsey numbers", arXiv:2410.17197v2,
pp. 10–12 (https://arxiv.org/html/2410.17197v2#S4).
The common premise is equation (13) for one colour.
-/

open scoped BigOperators
namespace MulticolourRamsey

private theorem boost_log_product {ι : Type*} (B : Finset ι) (f : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (hf : ∀ j ∈ B, 1 ≤ f j)
    (hprod : δ / 4 * (∏ j ∈ B, f j) ≤ 1 + δ) :
    (∏ j ∈ B, f j) ≤ 5 / δ ∧
      (∑ j ∈ B, Real.log (f j)) ≤ (7 / 3) * Real.log (1 / δ) := by
  have hprod' : (∏ j ∈ B, f j) ≤ 5 / δ := by
    apply (le_div_iff₀ hδ).2
    linarith
  refine ⟨hprod', ?_⟩
  have hfpos : ∀ j ∈ B, 0 < f j := fun j hj => zero_lt_one.trans_le (hf j hj)
  have hlogprod := Real.log_le_log (Finset.prod_pos hfpos) hprod'
  rw [Real.log_prod (fun j hj => (hfpos j hj).ne'), Real.log_div (by norm_num) hδ.ne'] at hlogprod
  have h5 : 3 * Real.log (5 : ℝ) ≤ 4 * Real.log (4 : ℝ) := by
    have hp := Real.log_le_log
      (show 0 < (5 : ℝ) ^ 3 by norm_num)
      (show (5 : ℝ) ^ 3 ≤ (4 : ℝ) ^ 4 by norm_num)
    simpa [Real.log_pow] using hp
  have h4 : Real.log 4 ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hδ).2
    linarith
  have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
    rw [Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub]
  linarith

private theorem count_from_log_product {ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    {δ t lam₀ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hlamt : lam₀ ≤ t) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hsum : (∑ j ∈ B, Real.log (1 + lam j / t)) ≤ (7 / 3) * Real.log (1 / δ)) :
    (B.card : ℝ) ≤ 4 * Real.log (1 / δ) * t / lam₀ := by
  let x := lam₀ / t
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxmax : x ≤ 1 := (div_le_one ht).2 hlamt
  have hsmall : (2 / 3) * x ≤ Real.log (1 + x) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hx)
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxmax)]
  have hterm (j : ι) (hj : j ∈ B) : (2 / 3) * x ≤ Real.log (1 + lam j / t) := by
    apply hsmall.trans (Real.log_le_log (by positivity) _)
    dsimp [x]
    exact add_le_add_right ((div_le_div_iff_of_pos_right ht).2 (hlam j hj)) 1
  have hcount : (B.card : ℝ) * ((2 / 3) * x) ≤ (7 / 3) * Real.log (1 / δ) := by
    have hsum' := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum'
    exact hsum'.trans hsum
  have hlog : 0 ≤ Real.log (1 / δ) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).2
    linarith
  apply (le_div_iff₀ h₀).2
  have hcount' := mul_le_mul_of_nonneg_right hcount ht.le
  have hxt : x * t = lam₀ := by dsimp [x]; exact div_mul_cancel₀ _ ht.ne'
  have hbalance : (B.card : ℝ) * ((2 / 3) * x) * t = (2 / 3) * (B.card : ℝ) * lam₀ := by
    rw [← hxt]
    ring
  rw [hbalance] at hcount'
  nlinarith [mul_nonneg hlog ht.le]

private theorem individual_sqrt_bound {δ t lam₀ lam : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (h₀ : 0 < lam₀) (hsize : lam₀ ≤ δ * t)
    (hlam : lam₀ ≤ lam) (hmax : 1 + lam / t ≤ 5 / δ) :
    Real.sqrt lam ≤ (3 * t / Real.sqrt lam₀) * Real.log (1 + lam / t) := by
  let x := lam / t
  have hlampos : 0 < lam := h₀.trans_le hlam
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxt : x * t = lam := by dsimp [x]; exact div_mul_cancel₀ _ ht.ne'
  have hlog := Real.le_log_one_add_of_nonneg hx
  have hs₀ : 0 < Real.sqrt lam₀ := Real.sqrt_pos.2 h₀
  have hs : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  suffices h : Real.sqrt lam * Real.sqrt lam₀ ≤ 3 * t * Real.log (1 + x) by
    rw [div_mul_eq_mul_div₀]
    exact (le_div_iff₀ hs₀).2 h
  by_cases hsmall : x ≤ 2
  · have hxlog : x / 2 ≤ Real.log (1 + x) := by
      apply le_trans _ hlog
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hsmall)]
    have hlamlog : lam ≤ 2 * t * Real.log (1 + x) := by
      linarith [mul_le_mul_of_nonneg_right hxlog ht.le]
    have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam) hs
    rw [Real.mul_self_sqrt hlampos.le] at hmul
    have hlog0 : 0 ≤ Real.log (1 + x) :=
      (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2)).trans hxlog
    linarith [mul_nonneg ht.le hlog0]
  · have hone : 1 ≤ Real.log (1 + x) := by
      apply le_trans _ hlog
      apply (le_div_iff₀ (by positivity)).2
      linarith
    have hlammax : lam * δ ≤ 5 * t := by
      have hxδ : (1 + x) * δ ≤ 5 := (le_div_iff₀ hδ).1 hmax
      calc
        lam * δ = x * t * δ := by rw [hxt]
        _ ≤ (1 + x) * δ * t := by nlinarith [mul_nonneg hδ.le ht.le]
        _ ≤ 5 * t := mul_le_mul_of_nonneg_right hxδ ht.le
    have hprod := mul_le_mul_of_nonneg_left hsize hlampos.le
    have hscaled := mul_le_mul_of_nonneg_right hlammax ht.le
    have hsqr : Real.sqrt lam * Real.sqrt lam₀ ≤ 3 * t := by
      rw [← Real.sqrt_mul hlampos.le]
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [sq_nonneg t]
    exact hsqr.trans (le_mul_of_one_le_right (by positivity) hone)

private theorem sqrt_from_log_product {ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    {δ t lam₀ : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hsize : lam₀ ≤ δ * t) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hprod : (∏ j ∈ B, (1 + lam j / t)) ≤ 5 / δ)
    (hsum : (∑ j ∈ B, Real.log (1 + lam j / t)) ≤ (7 / 3) * Real.log (1 / δ)) :
    (∑ j ∈ B, Real.sqrt (lam j)) ≤ 7 * Real.log (1 / δ) * t / Real.sqrt lam₀ := by
  classical
  have hterms (j : ι) (hj : j ∈ B) : 1 ≤ 1 + lam j / t := by
    have := div_nonneg ((h₀.trans_le (hlam j hj)).le) ht.le
    linarith
  calc
    (∑ j ∈ B, Real.sqrt (lam j)) ≤
        ∑ j ∈ B, (3 * t / Real.sqrt lam₀) * Real.log (1 + lam j / t) := by
      apply Finset.sum_le_sum
      intro j hj
      apply individual_sqrt_bound hδ ht h₀ hsize (hlam j hj)
      apply le_trans _ hprod
      have h := Finset.prod_le_prod_of_subset_of_one_le
        (f := fun k => 1 + lam k / t)
        (Finset.singleton_subset_iff.2 hj)
        (fun k hk => by simpa [Finset.mem_singleton.1 hk] using (zero_le_one.trans (hterms j hj)))
        (fun k hk _ => hterms k hk)
      simpa only [Finset.prod_singleton] using h
    _ = (3 * t / Real.sqrt lam₀) * (∑ j ∈ B, Real.log (1 + lam j / t)) := by
      rw [Finset.mul_sum]
    _ ≤ (3 * t / Real.sqrt lam₀) * ((7 / 3) * Real.log (1 / δ)) := by
      gcongr
    _ = 7 * Real.log (1 / δ) * t / Real.sqrt lam₀ := by ring

private theorem density_boost_budget_aux (ι : Type*) (B : Finset ι) (lam : ι → ℝ)
    (δ t lam₀ : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hprod : δ / 4 * (∏ j ∈ B, (1 + lam j / t)) ≤ 1 + δ) :
    (lam₀ ≤ t → (B.card : ℝ) ≤ 4 * Real.log (1 / δ) * t / lam₀) ∧
      (lam₀ ≤ δ * t →
        (∑ j ∈ B, Real.sqrt (lam j)) ≤ 7 * Real.log (1 / δ) * t / Real.sqrt lam₀) := by
  have hterms (j : ι) (hj : j ∈ B) : 1 ≤ 1 + lam j / t := by
    have := div_nonneg ((h₀.trans_le (hlam j hj)).le) ht.le
    linarith
  obtain ⟨hmax, hlog⟩ := boost_log_product B (fun j => 1 + lam j / t) hδ hδmax hterms hprod
  exact ⟨fun h => count_from_log_product B lam hδ hδmax ht h₀ h hlam hlog,
    fun h => sqrt_from_log_product B lam hδ ht h₀ h hlam hmax hlog⟩

end MulticolourRamsey

theorem solution (ι : Type*) (B : Finset ι) (lam : ι → ℝ)
    (δ t lam₀ : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hprod : δ / 4 * (∏ j ∈ B, (1 + lam j / t)) ≤ 1 + δ) :
    (lam₀ ≤ t → (B.card : ℝ) ≤ 4 * Real.log (1 / δ) * t / lam₀) ∧
      (lam₀ ≤ δ * t →
        (∑ j ∈ B, Real.sqrt (lam j)) ≤ 7 * Real.log (1 / δ) * t / Real.sqrt lam₀) := MulticolourRamsey.density_boost_budget_aux ι B lam δ t lam₀ hδ hδmax ht h₀ hlam hprod

#print axioms solution
