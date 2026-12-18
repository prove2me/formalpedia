-- Prove2me | solution 1 for NetServicePricing.fact_8
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:08:05.974933+00:00
-- url     : https://prove2.me/submissions/129c92ae-f298-4802-b32e-20f27fe10f48

import Mathlib

open Matrix

private lemma log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x + x * Real.log y - x * Real.log x ≤ y := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, hy.le]
  have ht := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne', le_sub_iff_add_le, le_div_iff₀ h] at ht
  linarith only [ht]

-- A lower bound on the weighted mean of the logarithms gives one on the mean.
private lemma weighted_bound {n : ℕ} (w f : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 < w i → 0 < f i)
    (x : ℝ) (hx : 0 ≤ x) (h : (∑ i, w i) * Real.log x ≤ w ⬝ᵥ (Real.log ∘ f)) :
    (∑ i, w i) * x ≤ w ⬝ᵥ f := by
  calc
    _ ≤ ((∑ i, w i) + w ⬝ᵥ (Real.log ∘ f) - (∑ i, w i) * Real.log x) * x :=
      mul_le_mul_of_nonneg_right (by linarith only [h]) hx
    _ = ∑ i, w i * (x + x * Real.log (f i) - x * Real.log x) := by
      simp only [dotProduct, Function.comp_apply, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hw i).eq_or_lt with hi | hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left (log_tangent hx (hf i hi)) hi.le

-- Unnormalized Jensen inequality, including rows of weight zero.
private lemma row_log {n : ℕ} (w f : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 < w i → 0 < f i) :
    (0 < w ⬝ᵥ 1 → 0 < w ⬝ᵥ f) ∧
    (w ⬝ᵥ 1) * Real.log (w ⬝ᵥ 1) + w ⬝ᵥ (Real.log ∘ f) ≤
      (w ⬝ᵥ 1) * Real.log (w ⬝ᵥ f) := by
  rw [dotProduct_one]
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)).eq_or_lt with hz | hs
  · have hzero : w = 0 := (Fintype.sum_eq_zero_iff_of_nonneg (show 0 ≤ w from hw)).mp hz.symm
    simp [hzero]
  let m := (w ⬝ᵥ (Real.log ∘ f)) / ∑ i, w i
  have hm : (∑ i, w i) * m = w ⬝ᵥ (Real.log ∘ f) := mul_div_cancel₀ _ hs.ne'
  have h := weighted_bound w f hw hf (Real.exp m) (Real.exp_pos m).le
    (by rw [Real.log_exp, hm])
  have hp := mul_pos hs (Real.exp_pos m)
  refine ⟨fun _ => hp.trans_le h, ?_⟩
  have hl := Real.log_le_log hp h
  rw [Real.log_mul hs.ne' (Real.exp_pos m).ne', Real.log_exp] at hl
  rw [← hm, ← mul_add]
  exact mul_le_mul_of_nonneg_left hl hs.le

theorem solution{n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hsymm : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    (n : ℝ) ^ ((1 : ℤ) - k) * ((A *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ (1 : Fin n → ℝ)) ^ k ≤
      (A ^ k *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ (1 : Fin n → ℝ) := by
  cases k with
  | zero => simp [dotProduct_one]
  | succ k =>
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let d := A *ᵥ (1 : Fin n → ℝ)
    have hd (i : Fin n) : 0 ≤ d i := by
      change 0 ≤ A i ⬝ᵥ 1
      rw [dotProduct_one]
      exact Finset.sum_nonneg (fun j _ => hnn i j)
    have mass (x : Fin n → ℝ) : (∑ i, (A *ᵥ x) i) = d ⬝ᵥ x := by
      rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose, hsymm.eq]
    have walks (l : ℕ) :
        (∀ i, 0 < d i → 0 < (A ^ l *ᵥ 1) i) ∧
        (l : ℝ) * (d ⬝ᵥ (Real.log ∘ d)) ≤ d ⬝ᵥ (Real.log ∘ (A ^ l *ᵥ 1)) := by
      induction l with
      | zero => simp [dotProduct]
      | succ l ih =>
        rw [pow_succ' A, ← mulVec_mulVec]
        let f := A ^ l *ᵥ (1 : Fin n → ℝ)
        have row (i : Fin n) := row_log (A i) f (hnn i) (fun j hj => ih.1 j (by
          change 0 < A j ⬝ᵥ 1
          rw [dotProduct_one]
          have hji : 0 < A j i := by rwa [hsymm.apply i j]
          exact hji.trans_le (Finset.single_le_sum (fun t _ => hnn j t) (Finset.mem_univ i))))
        refine ⟨fun i => (row i).1, ?_⟩
        have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (row i).2)
        rw [Finset.sum_add_distrib] at h
        change d ⬝ᵥ (Real.log ∘ d) + (∑ i, (A *ᵥ (Real.log ∘ f)) i) ≤
          d ⬝ᵥ (Real.log ∘ (A *ᵥ f)) at h
        rw [mass] at h
        rw [Nat.cast_succ, add_mul, one_mul, add_comm]
        exact (add_le_add le_rfl ih.2).trans h
    let S := ∑ i, d i
    let r := S / n
    have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hd i)
    have hr : 0 ≤ r := div_nonneg hS hn'.le
    have degree : S * Real.log r ≤ d ⬝ᵥ (Real.log ∘ d) := by
      rcases hS.eq_or_lt with hz | hs
      · have hzero : d = 0 := (Fintype.sum_eq_zero_iff_of_nonneg (show 0 ≤ d from hd)).mp hz.symm
        rw [← hz, zero_mul, hzero, zero_dotProduct]
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => log_tangent (hd i) (show 0 < r from div_pos hs hn'))
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (n : ℝ) * r = S from mul_div_cancel₀ _ hn'.ne'] at h
      change S + S * Real.log r - d ⬝ᵥ (Real.log ∘ d) ≤ S at h
      linarith only [h]
    rw [pow_succ' A, ← mulVec_mulVec, dotProduct_one, dotProduct_one, mass (A ^ k *ᵥ 1),
      show (1 : ℤ) - ↑(k + 1) = -(k : ℤ) by omega, _root_.zpow_neg, _root_.zpow_natCast]
    calc
      _ = S * r ^ k := by
        change ((n : ℝ) ^ k)⁻¹ * S ^ (k + 1) = _
        rw [pow_succ, show r = S / n from rfl, div_pow, div_eq_mul_inv]
        ring
      _ ≤ _ := by
        apply weighted_bound d _ hd (walks k).1 _ (pow_nonneg hr k)
        rw [Real.log_pow, mul_left_comm]
        exact (mul_le_mul_of_nonneg_left degree (Nat.cast_nonneg k)).trans (walks k).2
