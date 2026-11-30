-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_minimizer_order_preserving_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:05.51689+00:00
-- url     : https://prove2.me/submissions/65131d08-b7ed-48fa-be4e-9a1e309d92e5

import Mathlib

open Finset

theorem solution {K : ℕ} (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : Differentiable ℝ φ) (hsym : ∀ z : ℝ, 0 < z → φ z < φ (-z))
    (hd0 : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, ∑ c, (q c * φ (f c) + (1 - q c) * φ (-f c)) ≤
      ∑ c, (q c * φ (g c) + (1 - q c) * φ (-g c)))
    (i j : Fin K) (hij : q i < q j) : f i < f j := by
  have dmono : ∀ x y : ℝ, x ≤ y → deriv φ x ≤ deriv φ y := fun x y hxy =>
    hconv.monotoneOn_deriv (fun z _ => hdiff z) (Set.mem_univ x) (Set.mem_univ y) hxy
  have hq1' : ∀ c, q c ≤ 1 := by
    intro c
    have := single_le_sum (f := q) (fun k _ => hq0 k) (mem_univ c)
    linarith
  -- coordinatewise minimality
  have hcoord : ∀ c (x : ℝ), q c * φ (f c) + (1 - q c) * φ (-f c) ≤
      q c * φ x + (1 - q c) * φ (-x) := by
    intro c x
    have h := hf (Function.update f c x)
    rw [← add_sum_erase _ _ (mem_univ c), ← add_sum_erase _ _ (mem_univ c)] at h
    have hrest : ∑ k ∈ univ.erase c, (q k * φ (Function.update f c x k) +
        (1 - q k) * φ (-Function.update f c x k)) =
        ∑ k ∈ univ.erase c, (q k * φ (f k) + (1 - q k) * φ (-f k)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [hrest, Function.update_self] at h
    linarith
  -- first-order condition
  have hfoc : ∀ c, q c * deriv φ (f c) = (1 - q c) * deriv φ (-f c) := by
    intro c
    have hloc : IsLocalMin (fun x => q c * φ x + (1 - q c) * φ (-x)) (f c) :=
      Filter.Eventually.of_forall fun x => hcoord c x
    have hd : HasDerivAt (fun x => q c * φ x + (1 - q c) * φ (-x))
        (q c * deriv φ (f c) + (1 - q c) * (deriv φ (-f c) * (-1))) (f c) := by
      refine ((hdiff _).hasDerivAt.const_mul _).add ?_
      exact ((hdiff _).hasDerivAt.comp (f c) (hasDerivAt_neg (f c))).const_mul _
    have := hloc.hasDerivAt_eq_zero hd
    linarith
  -- core lemma
  have L : ∀ r r' a b : ℝ, 0 ≤ r → r < r' → r' ≤ 1 → r < 1 / 2 →
      (∀ x, r * φ a + (1 - r) * φ (-a) ≤ r * φ x + (1 - r) * φ (-x)) →
      r * deriv φ a = (1 - r) * deriv φ (-a) →
      r' * deriv φ b = (1 - r') * deriv φ (-b) → a < b := by
    intro r r' a b hr0 hrr hr'1 hrh hmina hfa hfb
    -- sign: a < 0
    have ha : a < 0 := by
      rcases lt_trichotomy a 0 with h | h | h
      · exact h
      · subst h
        simp only [neg_zero] at hfa
        have : (2 * r - 1) * deriv φ 0 = 0 := by linarith
        rcases mul_eq_zero.1 this with h1 | h1
        · linarith
        · linarith
      · have h1 := hmina (-a)
        simp only [neg_neg] at h1
        have h2 := hsym a h
        nlinarith
    by_contra hba
    push Not at hba
    have hda : deriv φ a < 0 := lt_of_le_of_lt (dmono a 0 ha.le) hd0
    have hdb : deriv φ b ≤ deriv φ a := dmono b a hba
    have hr'1' : r' < 1 := by
      rcases hr'1.lt_or_eq with h | h
      · exact h
      · subst h; simp at hfb; linarith
    have hneg : deriv φ (-a) ≤ deriv φ (-b) := dmono (-a) (-b) (by linarith)
    have e1 : (1 - r) * (1 - r') * deriv φ (-a) ≤ (1 - r) * (1 - r') * deriv φ (-b) :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg (by linarith) (by linarith))
    have e2 : (1 - r') * (r * deriv φ a) ≤ (1 - r) * (r' * deriv φ b) := by
      have := e1
      calc (1 - r') * (r * deriv φ a) = (1 - r') * ((1 - r) * deriv φ (-a)) := by rw [hfa]
        _ = (1 - r) * (1 - r') * deriv φ (-a) := by ring
        _ ≤ (1 - r) * (1 - r') * deriv φ (-b) := e1
        _ = (1 - r) * ((1 - r') * deriv φ (-b)) := by ring
        _ = (1 - r) * (r' * deriv φ b) := by rw [hfb]
    have e3 : (1 - r) * r' * deriv φ b ≤ (1 - r) * r' * deriv φ a :=
      mul_le_mul_of_nonneg_left hdb (mul_nonneg (by linarith) (by linarith))
    have e4 : ((1 - r) * r' - (1 - r') * r) * deriv φ a < 0 :=
      mul_neg_of_pos_of_neg (by nlinarith) hda
    nlinarith
  by_cases hqi : q i < 1 / 2
  · exact L (q i) (q j) (f i) (f j) (hq0 i) hij (hq1' j) hqi (hcoord i) (hfoc i) (hfoc j)
  · push Not at hqi
    have := L (1 - q j) (1 - q i) (-f j) (-f i) (by linarith [hq1' j]) (by linarith)
      (by linarith [hq0 i]) (by linarith)
      (fun x => by
        have h := hcoord j (-x)
        simp only [neg_neg] at h ⊢
        linarith)
      (by simp only [neg_neg]; linarith [hfoc j])
      (by simp only [neg_neg]; linarith [hfoc i])
    linarith
