-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_fixed_point_sharp_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:53:20.481479+00:00
-- url     : https://prove2.me/submissions/a5310fd9-7e3c-4ae4-a4dd-213be51b974d

import Mathlib

open Finset

namespace CSFAux

lemma sum_max_split {k : ℕ} (D : Fin k → ℝ) (θ : ℝ) :
    ∑ r, max θ (D r) = ∑ r ∈ univ.filter (fun r => θ < D r), D r +
      ((k : ℝ) - (univ.filter (fun r => θ < D r)).card) * θ := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun r => θ < D r)]
  have h1 : ∑ r ∈ univ.filter (fun r => θ < D r), max θ (D r) =
      ∑ r ∈ univ.filter (fun r => θ < D r), D r :=
    Finset.sum_congr rfl fun r hr => max_eq_right (le_of_lt (Finset.mem_filter.1 hr).2)
  have h2 : ∑ r ∈ univ.filter (fun r => ¬ θ < D r), max θ (D r) =
      ∑ r ∈ univ.filter (fun r => ¬ θ < D r), θ :=
    Finset.sum_congr rfl fun r hr => max_eq_left (not_lt.1 (Finset.mem_filter.1 hr).2)
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun r => θ < D r)
  rw [card_univ, Fintype.card_fin] at hc
  have hc' : ((univ.filter (fun r => ¬ θ < D r)).card : ℝ) =
      (k : ℝ) - (univ.filter (fun r => θ < D r)).card := by
    have hc2 : ((univ.filter (fun r => θ < D r)).card : ℝ) + ((univ.filter (fun r => ¬ θ < D r)).card : ℝ) = k := by exact_mod_cast hc
    linarith
  rw [h1, h2, sum_const, nsmul_eq_mul, hc']

/-- termwise comparison: sum of differences of maxima bounded by count outside `S`. -/
lemma diff_bound {k : ℕ} (D : Fin k → ℝ) (a b : ℝ) (hab : a ≤ b) :
    0 ≤ ∑ r, (max b (D r) - max a (D r)) ∧
    ∑ r, (max b (D r) - max a (D r)) ≤
      ((k : ℝ) - (univ.filter (fun r => b < D r)).card) * (b - a) := by
  constructor
  · exact sum_nonneg fun r _ => sub_nonneg.2 (max_le_max hab le_rfl)
  · have hpt : ∀ r, max b (D r) - max a (D r) ≤ if b < D r then 0 else b - a := by
      intro r
      split_ifs with h
      · rw [max_eq_right h.le, max_eq_right (lt_of_le_of_lt hab h).le]; simp
      · push Not at h
        rw [max_eq_left h]
        linarith [le_max_left a (D r)]
    refine (sum_le_sum fun r _ => hpt r).trans (le_of_eq ?_)
    rw [Finset.sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
    have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun r => b < D r)
    rw [card_univ, Fintype.card_fin] at hc
    have hc' : ((univ.filter (fun r => ¬ b < D r)).card : ℝ) =
        (k : ℝ) - (univ.filter (fun r => b < D r)).card := by
      have hc2 : ((univ.filter (fun r => b < D r)).card : ℝ) + ((univ.filter (fun r => ¬ b < D r)).card : ℝ) = k := by exact_mod_cast hc
      linarith
    rw [hc']

lemma excess_anti {k : ℕ} (D : Fin k → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∑ r, (max b (D r) - b) ≤ ∑ r, (max a (D r) - a) := by
  refine sum_le_sum fun r _ => ?_
  rcases le_total b (D r) with h | h
  · rw [max_eq_right h, max_eq_right (hab.trans h)]; linarith
  · rw [max_eq_left h]; linarith [le_max_left a (D r)]

end CSFAux

open CSFAux in
theorem solution :
    let F : (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ := fun k D θ => ((∑ r, max θ (D r)) - 1) / k
    let U : (k : ℕ) → (Fin k → ℝ) → ℝ → Finset (Fin k) := fun k D θ =>
      univ.filter (fun r => θ < D r)
    (∀ (k : ℕ) (hk : 0 < k) (D : Fin k → ℝ),
      (∀ θ, F k D θ = (1 - ((U k D θ).card : ℝ) / k) * θ + ((∑ r ∈ U k D θ, D r) - 1) / k) ∧
      (∀ θs, F k D θs = θs →
        1 ≤ (U k D θs).card ∧ θs = ((∑ r ∈ U k D θs, D r) - 1) / (U k D θs).card) ∧
      (∀ θs θ, F k D θs = θs → θ ≤ θs →
        θ ≤ F k D θ ∧ F k D θ ≤ θs ∧
        θs - F k D θ ≤ (1 - ((U k D θs).card : ℝ) / k) * (θs - θ)) ∧
      (∀ θs θ, F k D θs = θs → θs ≤ θ →
        F k D θ ≤ θ ∧ θs ≤ F k D θ ∧
        F k D θ - θs ≤ (1 - ((U k D θ).card : ℝ) / k) * (θ - θs)) ∧
      (∀ θ, θ ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) D →
        F k D θ ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) D) ∧
      F k D (univ.inf' (univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) D) = ((∑ r, D r) - 1) / k) ∧
    (∃ (D : Fin 3 → ℝ) (θs θ : ℝ), F 3 D θs = θs ∧ θ < D 2 ∧ θ < θs ∧
      (U 3 D θs).card = 1 ∧ (U 3 D θ).card = 3 ∧
      (1 - ((U 3 D θ).card : ℝ) / 3) * |θ - θs| < |F 3 D θ - θs|) := by
  intro F U
  refine ⟨fun k hk D => ?_, ?_⟩
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hFdef : ∀ θ, F k D θ * k = (∑ r, max θ (D r)) - 1 := by
      intro θ; simp only [F]; field_simp
    have h41 : ∀ θ, F k D θ = (1 - ((U k D θ).card : ℝ) / k) * θ +
        ((∑ r ∈ U k D θ, D r) - 1) / k := by
      intro θ; simp only [F, U]; rw [sum_max_split D θ]; field_simp; ring
    -- fixed point identity: Σ max θs D = k θs + 1
    have hfix : ∀ θs, F k D θs = θs → ∑ r, max θs (D r) = k * θs + 1 := by
      intro θs h; have := hFdef θs; rw [h] at this; linarith
    refine ⟨h41, ?_, ?_, ?_, ?_, ?_⟩
    · intro θs h
      have e := h41 θs
      rw [h] at e
      have hs : ((U k D θs).card : ℝ) * θs = (∑ r ∈ U k D θs, D r) - 1 := by
        field_simp at e; linarith
      have hne : (U k D θs).card ≠ 0 := by
        intro h0
        rw [h0] at hs
        have hempty : U k D θs = ∅ := Finset.card_eq_zero.1 h0
        rw [hempty] at hs; simp at hs
      refine ⟨Nat.one_le_iff_ne_zero.2 hne, ?_⟩
      have : ((U k D θs).card : ℝ) ≠ 0 := by exact_mod_cast hne
      field_simp; linarith
    · intro θs θ h hle
      obtain ⟨b0, b1⟩ := diff_bound D θ θs hle
      have hdiff : θs - F k D θ = (∑ r, (max θs (D r) - max θ (D r))) / k := by
        rw [sum_sub_distrib]
        have e1 := hfix θs h; have e2 := hFdef θ
        field_simp; linarith
      have hexc := excess_anti D θ θs hle
      refine ⟨?_, ?_, ?_⟩
      · have : F k D θ - θ = ((∑ r, (max θ (D r) - θ)) - 1) / k := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have e2 := hFdef θ; field_simp; linarith
        have h1 : ∑ r, (max θs (D r) - θs) = 1 := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hfix θs h]
          ring
        have : 0 ≤ F k D θ - θ := by
          rw [this]; apply div_nonneg _ hkpos.le; linarith
        linarith
      · have : 0 ≤ θs - F k D θ := by rw [hdiff]; exact div_nonneg b0 hkpos.le
        linarith
      · rw [hdiff, div_le_iff₀ hkpos]
        calc ∑ r, (max θs (D r) - max θ (D r))
            ≤ ((k : ℝ) - (univ.filter (fun r => θs < D r)).card) * (θs - θ) := b1
          _ = (1 - ((U k D θs).card : ℝ) / k) * (θs - θ) * k := by
            simp only [U]; field_simp
    · intro θs θ h hle
      obtain ⟨b0, b1⟩ := diff_bound D θs θ hle
      have hdiff : F k D θ - θs = (∑ r, (max θ (D r) - max θs (D r))) / k := by
        rw [sum_sub_distrib]
        have e1 := hfix θs h; have e2 := hFdef θ
        field_simp; linarith
      have hexc := excess_anti D θs θ hle
      refine ⟨?_, ?_, ?_⟩
      · have : F k D θ - θ = ((∑ r, (max θ (D r) - θ)) - 1) / k := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have e2 := hFdef θ; field_simp; linarith
        have h1 : ∑ r, (max θs (D r) - θs) = 1 := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hfix θs h]
          ring
        have : F k D θ - θ ≤ 0 := by
          rw [this]; apply div_nonpos_of_nonpos_of_nonneg _ hkpos.le; linarith
        linarith
      · have : 0 ≤ F k D θ - θs := by rw [hdiff]; exact div_nonneg b0 hkpos.le
        linarith
      · rw [hdiff, div_le_iff₀ hkpos]
        calc ∑ r, (max θ (D r) - max θs (D r))
            ≤ ((k : ℝ) - (univ.filter (fun r => θ < D r)).card) * (θ - θs) := b1
          _ = (1 - ((U k D θ).card : ℝ) / k) * (θ - θs) * k := by
            simp only [U]; field_simp
    · intro θ hθ
      set M := univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) D
      simp only [F]
      rw [div_le_iff₀ hkpos]
      have : ∑ r, max θ (D r) ≤ ∑ _r : Fin k, M :=
        sum_le_sum fun r _ => max_le hθ (le_sup' D (mem_univ r))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    · simp only [F]
      congr 2
      exact sum_congr rfl fun r _ => max_eq_right (inf'_le D (mem_univ r))
  · refine ⟨![10, 1/2, 2/5], 9, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [F, Fin.sum_univ_three]; simp; norm_num
    · simp
    · norm_num
    · simp only [U]
      have : univ.filter (fun r : Fin 3 => (9 : ℝ) < (![10, 1/2, 2/5] : Fin 3 → ℝ) r) = {0} := by
        ext r; fin_cases r <;> norm_num
      rw [this]; rfl
    · simp only [U]
      have : univ.filter (fun r : Fin 3 => (0 : ℝ) < (![10, 1/2, 2/5] : Fin 3 → ℝ) r) = univ := by
        ext r; fin_cases r <;> norm_num
      rw [this]; rfl
    · have : univ.filter (fun r : Fin 3 => (0 : ℝ) < (![10, 1/2, 2/5] : Fin 3 → ℝ) r) = univ := by
        ext r; fin_cases r <;> norm_num
      simp only [U, F, this, Fin.sum_univ_three]
      simp
      norm_num [abs_of_neg]
