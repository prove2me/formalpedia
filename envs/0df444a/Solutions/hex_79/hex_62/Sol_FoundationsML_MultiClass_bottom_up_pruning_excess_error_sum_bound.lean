-- Prove2me | solution 1 for FoundationsML.MultiClass.bottom_up_pruning_excess_error_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:09:35.287212+00:00
-- url     : https://prove2.me/submissions/d28ca94b-0989-465a-84dc-4ac7902a68b7

import Mathlib

open Finset

theorem solution {ι : Type*} (V : Finset ι) (m n δ t sopt lopt : ℝ) (hm : 0 < m) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδm : δ ≤ m) (hδt : δ ≤ t) (hts : t ≤ sopt) (hlo : 0 ≤ lopt) (hV : (V.card : ℝ) ≤ t)
    (p mv l sz : ι → ℝ)
    (hp : ∀ v ∈ V, 0 ≤ p v) (hmv : ∀ v ∈ V, 0 < mv v) (hl : ∀ v ∈ V, 0 ≤ l v)
    (hlopt : ∀ v ∈ V, l v ≤ lopt) (hsz : ∀ v ∈ V, 0 ≤ sz v) (hszsum : ∑ v ∈ V, sz v ≤ sopt)
    (hmsum : ∑ v ∈ V.filter (fun v => 12 * Real.log (t / δ) / m < p v), mv v ≤ m * lopt) :
    -- `r_v = (ℓ_v + s_v) log n + log (m/δ)` is the complexity term of node `v`
    let r : ι → ℝ := fun v => (l v + sz v) * Real.log n + Real.log (m / δ)
    (∀ v ∈ V, r v ≤ mv v) →
    -- Lemma 4 event: every node with `p_v > 12 log(t/δ)/m` has `p_v < 2 p̂_v = 2 m_v / m`
    (∀ v ∈ V, 12 * Real.log (t / δ) / m < p v → p v < 2 * mv v / m) →
    ∑ v ∈ V, Real.sqrt (r v / mv v) * p v ≤
      12 * Real.log (sopt / δ) * sopt / m +
        2 / m * Real.sqrt (sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) * (m * lopt)) := by
  intro r hrm hL4
  set θ := 12 * Real.log (t / δ) / m with hθ
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hlogm : 0 ≤ Real.log (m / δ) := Real.log_nonneg ((one_le_div hδ).2 hδm)
  have ht0 : 0 < t := lt_of_lt_of_le hδ hδt
  have hlogt : 0 ≤ Real.log (t / δ) := Real.log_nonneg ((one_le_div hδ).2 hδt)
  have hθ0 : 0 ≤ θ := by positivity
  have hθs : θ ≤ 12 * Real.log (sopt / δ) / m := by
    rw [hθ]
    have : Real.log (t / δ) ≤ Real.log (sopt / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hts hδ.le)
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  have hr0 : ∀ v ∈ V, 0 ≤ r v := fun v hv => by
    have := hl v hv; have := hsz v hv; simp only [r]; positivity
  -- split into small and large `p_v`
  set V' := V.filter (fun v => θ < p v) with hV'
  rw [← sum_filter_add_sum_filter_not V (fun v => θ < p v)]
  -- the small part
  have hsmall : ∑ v ∈ V.filter (fun v => ¬ θ < p v), Real.sqrt (r v / mv v) * p v ≤
      12 * Real.log (sopt / δ) * sopt / m := by
    have h1 : ∀ v ∈ V.filter (fun v => ¬ θ < p v), Real.sqrt (r v / mv v) * p v ≤ θ := by
      intro v hv
      rw [mem_filter] at hv
      have hle : r v / mv v ≤ 1 := (div_le_one (hmv v hv.1)).2 (hrm v hv.1)
      have hs1 : Real.sqrt (r v / mv v) ≤ 1 := Real.sqrt_le_one.mpr hle
      push Not at hv
      calc Real.sqrt (r v / mv v) * p v ≤ 1 * p v :=
            mul_le_mul_of_nonneg_right hs1 (hp v hv.1)
        _ ≤ θ := by linarith [hv.2]
    have h2 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul] at h2
    have hc : ((V.filter (fun v => ¬ θ < p v)).card : ℝ) ≤ sopt := by
      have := card_filter_le V (fun v => ¬ θ < p v)
      have : ((V.filter (fun v => ¬ θ < p v)).card : ℝ) ≤ V.card := by exact_mod_cast this
      linarith
    have hs0 : 0 ≤ sopt := by linarith
    calc _ ≤ _ := h2
      _ ≤ sopt * (12 * Real.log (sopt / δ) / m) :=
          mul_le_mul hc hθs hθ0 hs0
      _ = 12 * Real.log (sopt / δ) * sopt / m := by ring
  -- the large part
  have hlarge : ∑ v ∈ V', Real.sqrt (r v / mv v) * p v ≤
      2 / m * Real.sqrt (sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) * (m * lopt)) := by
    have h1 : ∀ v ∈ V', Real.sqrt (r v / mv v) * p v ≤ 2 / m * (Real.sqrt (r v) * Real.sqrt (mv v)) := by
      intro v hv
      rw [hV', mem_filter] at hv
      have hpv := (hL4 v hv.1 hv.2).le
      have hm0 := hmv v hv.1
      calc Real.sqrt (r v / mv v) * p v ≤ Real.sqrt (r v / mv v) * (2 * mv v / m) :=
            mul_le_mul_of_nonneg_left hpv (Real.sqrt_nonneg _)
        _ = 2 / m * (Real.sqrt (r v) * Real.sqrt (mv v)) := by
          rw [Real.sqrt_div (hr0 v hv.1)]
          have hs := Real.sqrt_pos.2 hm0
          have h2 := Real.mul_self_sqrt hm0.le
          field_simp
          rw [pow_two, h2]
    have h2 := sum_le_sum h1
    rw [← mul_sum] at h2
    have cs := Real.sum_mul_le_sqrt_mul_sqrt V' (fun v => Real.sqrt (r v)) (fun v => Real.sqrt (mv v))
    have e1 : ∑ v ∈ V', Real.sqrt (r v) ^ 2 = ∑ v ∈ V', r v :=
      sum_congr rfl fun v hv => Real.sq_sqrt (hr0 v (mem_filter.1 hv).1)
    have e2 : ∑ v ∈ V', Real.sqrt (mv v) ^ 2 = ∑ v ∈ V', mv v :=
      sum_congr rfl fun v hv => Real.sq_sqrt (hmv v (mem_filter.1 hv).1).le
    rw [e1, e2] at cs
    -- bound `∑ r`
    have hrsum : ∑ v ∈ V', r v ≤ sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) := by
      have hc : (V'.card : ℝ) ≤ sopt := by
        have : (V'.card : ℝ) ≤ V.card := by exact_mod_cast card_filter_le V _
        linarith
      have e : ∑ v ∈ V', r v = (∑ v ∈ V', l v) * Real.log n + (∑ v ∈ V', sz v) * Real.log n +
          V'.card * Real.log (m / δ) := by
        simp only [r, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, add_mul]
      have hl' : ∑ v ∈ V', l v ≤ V'.card * lopt := by
        have := sum_le_sum fun v (hv : v ∈ V') => hlopt v (mem_filter.1 hv).1
        rwa [sum_const, nsmul_eq_mul] at this
      have hsz' : ∑ v ∈ V', sz v ≤ sopt :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ V)
          (fun v hv _ => hsz v hv)).trans hszsum
      rw [e]
      have hA : (∑ v ∈ V', l v) * Real.log n ≤ sopt * lopt * Real.log n := by
        apply mul_le_mul_of_nonneg_right _ hlogn
        exact hl'.trans (mul_le_mul_of_nonneg_right hc hlo)
      have hB : (∑ v ∈ V', sz v) * Real.log n ≤ sopt * Real.log n :=
        mul_le_mul_of_nonneg_right hsz' hlogn
      have hC : (V'.card : ℝ) * Real.log (m / δ) ≤ sopt * Real.log (m / δ) :=
        mul_le_mul_of_nonneg_right hc hlogm
      nlinarith
    have hmsum' : ∑ v ∈ V', mv v ≤ m * lopt := hmsum
    have hR0 : 0 ≤ ∑ v ∈ V', r v := sum_nonneg fun v hv => hr0 v (mem_filter.1 hv).1
    have hM0 : 0 ≤ ∑ v ∈ V', mv v := sum_nonneg fun v hv => (hmv v (mem_filter.1 hv).1).le
    have hsq : Real.sqrt (∑ v ∈ V', r v) * Real.sqrt (∑ v ∈ V', mv v) ≤
        Real.sqrt (sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) * (m * lopt)) := by
      rw [← Real.sqrt_mul hR0]
      exact Real.sqrt_le_sqrt (mul_le_mul hrsum hmsum' hM0 (hR0.trans hrsum))
    calc _ ≤ _ := h2
      _ ≤ 2 / m * Real.sqrt (sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) * (m * lopt)) :=
        mul_le_mul_of_nonneg_left (cs.trans hsq) (by positivity)
  linarith
