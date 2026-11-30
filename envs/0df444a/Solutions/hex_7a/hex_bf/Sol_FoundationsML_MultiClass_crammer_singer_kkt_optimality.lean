-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_kkt_optimality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:39.043904+00:00
-- url     : https://prove2.me/submissions/87ed2989-ed2c-49a7-ab4a-2cebfff52f79

import Mathlib

open Finset in
theorem solution {m k : ℕ} (K : Fin m → Fin m → ℝ) (hKs : ∀ i j, K i j = K j i)
    (hKpsd : ∀ d : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, K i j * d i * d j) (β : ℝ) (y : Fin m → Fin k)
    (τ : Fin m → Fin k → ℝ) :
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let Q : (Fin m → Fin k → ℝ) → ℝ := fun t =>
      1 / 2 * ∑ i, ∑ j, K i j * ∑ r, t i r * t j r - β * ∑ i, ∑ r, t i r * δ i r
    let F : Fin m → Fin k → ℝ := fun i r => ∑ j, K i j * τ j r - β * δ i r
    (∀ i r, τ i r ≤ δ i r) → (∀ i, ∑ r, τ i r = 0) →
      ((∀ t : Fin m → Fin k → ℝ, (∀ i r, t i r ≤ δ i r) → (∀ i, ∑ r, t i r = 0) → Q τ ≤ Q t) ↔
        ∀ i r s, τ i r < δ i r → F i s ≤ F i r) := by
  intro δ Q F hτ1 hτ2
  -- second-order expansion
  have hexp : ∀ d : Fin m → Fin k → ℝ, Q (fun i r => τ i r + d i r) =
      Q τ + ∑ i, ∑ r, F i r * d i r + 1 / 2 * ∑ i, ∑ j, K i j * ∑ r, d i r * d j r := by
    intro d
    have hcross : ∑ i, ∑ j, K i j * (∑ r, τ i r * d j r + ∑ r, d i r * τ j r) =
        2 * ∑ i, ∑ r, d i r * ∑ j, K i j * τ j r := by
      have h1 : ∑ i, ∑ j, K i j * ∑ r, τ i r * d j r = ∑ i, ∑ j, K i j * ∑ r, d i r * τ j r := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          rw [hKs]; congr 1; exact sum_congr rfl fun r _ => by ring
      have h2 : ∑ i, ∑ j, K i j * ∑ r, d i r * τ j r = ∑ i, ∑ r, d i r * ∑ j, K i j * τ j r := by
        refine sum_congr rfl fun i _ => ?_
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by ring
      have : ∑ i, ∑ j, K i j * (∑ r, τ i r * d j r + ∑ r, d i r * τ j r) =
          ∑ i, ∑ j, K i j * ∑ r, τ i r * d j r + ∑ i, ∑ j, K i j * ∑ r, d i r * τ j r := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by rw [mul_add]
      rw [this, h1, h2]; ring
    have hq : ∀ i j, K i j * ∑ r, (τ i r + d i r) * (τ j r + d j r) =
        K i j * ∑ r, τ i r * τ j r + K i j * ∑ r, (τ i r * d j r + d i r * τ j r) +
          K i j * ∑ r, d i r * d j r := by
      intro i j
      rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
      congr 1; exact sum_congr rfl fun r _ => by ring
    have hF : ∑ i, ∑ r, F i r * d i r =
        ∑ i, ∑ r, d i r * ∑ j, K i j * τ j r - β * ∑ i, ∑ r, d i r * δ i r := by
      simp only [F]
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => by ring
    simp only [Q]
    simp_rw [hq, sum_add_distrib]
    rw [hcross, hF]
    have : ∑ i, ∑ r, (τ i r + d i r) * δ i r = ∑ i, ∑ r, τ i r * δ i r + ∑ i, ∑ r, d i r * δ i r := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by
        rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [this]; ring
  have hquad : ∀ d : Fin m → Fin k → ℝ, 0 ≤ ∑ i, ∑ j, K i j * ∑ r, d i r * d j r := by
    intro d
    have : ∑ i, ∑ j, K i j * ∑ r, d i r * d j r = ∑ r, ∑ i, ∑ j, K i j * d i r * d j r := by
      calc ∑ i, ∑ j, K i j * ∑ r, d i r * d j r = ∑ i, ∑ j, ∑ r, K i j * d i r * d j r := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
        _ = ∑ i, ∑ r, ∑ j, K i j * d i r * d j r := sum_congr rfl fun i _ => sum_comm
        _ = _ := sum_comm
    rw [this]
    exact sum_nonneg fun r _ => hKpsd (fun i => d i r)
  constructor
  · -- necessity
    intro hopt i r s hr
    by_contra hlt
    push Not at hlt
    have hrs : r ≠ s := by rintro rfl; exact lt_irrefl _ hlt
    set g := F i s - F i r with hg
    have hg0 : 0 < g := by rw [hg]; linarith
    set ε := min (δ i r - τ i r) (g / (2 * (|K i i| + 1))) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
    set d : Fin m → Fin k → ℝ := fun j q =>
      if j = i then ε * ((if q = r then 1 else 0) - (if q = s then 1 else 0)) else 0 with hd
    have hfe1 : ∀ j q, τ j q + d j q ≤ δ j q := by
      intro j q
      simp only [hd]
      by_cases hj : j = i
      · subst hj
        by_cases hq : q = r
        · subst hq; simp [hrs]; linarith [min_le_left (δ j q - τ j q) (g / (2 * (|K j j| + 1)))]
        · by_cases hqs : q = s
          · subst hqs; simp [hq]; linarith [hτ1 j q]
          · simp [hq, hqs, hτ1 j q]
      · simp [hj, hτ1 j q]
    have hfe2 : ∀ j, ∑ q, (τ j q + d j q) = 0 := by
      intro j
      rw [sum_add_distrib, hτ2 j]
      simp only [hd]
      by_cases hj : j = i
      · simp [hj, ← mul_sum, sum_sub_distrib]
      · simp [hj]
    have := hopt _ hfe1 hfe2
    rw [hexp d] at this
    have hlin : ∑ j, ∑ q, F j q * d j q = ε * (F i r - F i s) := by
      simp only [hd]
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp only [if_true, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
        mem_univ]
      ring
    have hq2 : ∑ j, ∑ l, K j l * ∑ q, d j q * d l q = K i i * (2 * ε ^ 2) := by
      simp only [hd]
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp only [if_true]
      congr 1
      have : ∀ q : Fin k, ε * ((if q = r then (1 : ℝ) else 0) - if q = s then 1 else 0) *
          (ε * ((if q = r then 1 else 0) - if q = s then 1 else 0)) =
          ε ^ 2 * ((if q = r then 1 else 0) + (if q = s then 1 else 0)) := by
        intro q
        by_cases h1 : q = r
        · subst h1; simp only [hrs, if_false, if_true]; ring
        · by_cases h2 : q = s
          · subst h2; simp only [h1, if_false, if_true]; ring
          · simp only [h1, h2, if_false]; ring
      rw [sum_congr rfl fun q _ => this q, ← mul_sum, sum_add_distrib]
      simp
      ring
    rw [hlin, hq2] at this
    have hKb : K i i ≤ |K i i| + 1 := by linarith [le_abs_self (K i i)]
    have hε2 : ε * (2 * (|K i i| + 1)) ≤ g := by
      have := min_le_right (δ i r - τ i r) (g / (2 * (|K i i| + 1)))
      rw [← hε] at this
      rwa [le_div_iff₀ (by positivity)] at this
    have : ε * (F i r - F i s) + 1 / 2 * (K i i * (2 * ε ^ 2)) < 0 := by
      have e : ε * (F i r - F i s) + 1 / 2 * (K i i * (2 * ε ^ 2)) = ε * (-g + K i i * ε) := by
        rw [hg]; ring
      rw [e]
      apply mul_neg_of_pos_of_neg hε0
      have : K i i * ε ≤ (|K i i| + 1) * ε := mul_le_mul_of_nonneg_right hKb hε0.le
      nlinarith
    linarith
  · -- sufficiency
    intro hkkt t ht1 ht2
    set d : Fin m → Fin k → ℝ := fun i r => t i r - τ i r with hd
    have ht : t = fun i r => τ i r + d i r := by funext i r; simp [hd]
    rw [ht, hexp d]
    have hlin : 0 ≤ ∑ i, ∑ r, F i r * d i r := by
      refine sum_nonneg fun i _ => ?_
      haveI : Nonempty (Fin k) := ⟨y i⟩
      set v := univ.sup' univ_nonempty (F i) with hv
      have hd0 : ∑ r, d i r = 0 := by simp only [hd]; rw [sum_sub_distrib, ht2 i, hτ2 i]; ring
      have : ∑ r, F i r * d i r = ∑ r, (F i r - v) * d i r := by
        simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum, hd0]; ring
      rw [this]
      refine sum_nonneg fun r _ => ?_
      by_cases hr : τ i r < δ i r
      · have : F i r = v := le_antisymm (le_sup' _ (mem_univ r))
          (sup'_le _ _ fun s _ => hkkt i r s hr)
        rw [this]; simp
      · have he : τ i r = δ i r := le_antisymm (hτ1 i r) (not_lt.1 hr)
        apply mul_nonneg_of_nonpos_of_nonpos
        · linarith [le_sup' (F i) (mem_univ r)]
        · simp only [hd]; linarith [ht1 i r]
    have := hquad d
    linarith
