-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mo_training_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:41:04.355205+00:00
-- url     : https://prove2.me/submissions/69f4c7a9-ad17-450e-9f09-098dcb4b4e1e

import Mathlib

open Finset in
theorem solution (m k k' T : ℕ) (hm : 0 < m) (hk' : 0 < k') (y : Fin m → Fin k)
    (code : Fin k → Finset (Fin k')) (ρ : ℝ) (hρ : 0 < ρ)
    (hcode : ∀ l1 l2, l1 ≠ l2 → ρ ≤ (((code l1 \ code l2) ∪ (code l2 \ code l1)).card : ℝ))
    (α : ℕ → ℝ) (h : ℕ → Fin m → Fin k' → ℝ) (D : ℕ → Fin m → Fin k' → ℝ) (Z : ℕ → ℝ)
    (hD0 : ∀ i y', D 0 i y' = 1 / ((m : ℝ) * k'))
    (hZ : ∀ t, Z t = ∑ i, ∑ y', D t i y' *
      Real.exp (-(α t * (if y' ∈ code (y i) then 1 else -1) * h t i y')))
    (hD : ∀ t i y', D (t + 1) i y' = D t i y' *
      Real.exp (-(α t * (if y' ∈ code (y i) then 1 else -1) * h t i y')) / Z t) :
    let f : Fin m → Fin k' → ℝ := fun i y' => ∑ t ∈ range T, α t * h t i y'
    let H : Fin m → Finset (Fin k') := fun i => univ.filter (fun y' => 0 < f i y')
    ((univ.filter (fun i => ∃ l, l ≠ y i ∧
        ((H i \ code l) ∪ (code l \ H i)).card ≤
          ((H i \ code (y i)) ∪ (code (y i) \ H i)).card)).card : ℝ) / m ≤
        2 * k' / ρ * ∏ t ∈ range T, Z t ∧
    ((univ.filter (fun i => ∃ l, l ≠ y i ∧
        ∑ y', Real.exp (-((if y' ∈ code l then 1 else -1) * f i y')) ≤
          ∑ y', Real.exp (-((if y' ∈ code (y i) then 1 else -1) * f i y')))).card : ℝ) / m ≤
        k' / ρ * ∏ t ∈ range T, Z t := by
  intro f H
  set Ys : Fin m → Fin k' → ℝ := fun i y' => if y' ∈ code (y i) then 1 else -1 with hYs
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k' := by exact_mod_cast hk'
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin k') := ⟨⟨0, hk'⟩⟩
  -- positivity of the weights and the normalizers
  have hpos : ∀ t, (∀ i y', 0 < D t i y') ∧ 0 < Z t := by
    have hZp : ∀ t, (∀ i y', 0 < D t i y') → 0 < Z t := by
      intro t ht
      rw [hZ t]
      exact sum_pos (fun i _ => sum_pos (fun y' _ => mul_pos (ht i y') (Real.exp_pos _))
        univ_nonempty) univ_nonempty
    intro t
    induction t with
    | zero =>
      have h0 : ∀ i y', 0 < D 0 i y' := fun i y' => by rw [hD0]; positivity
      exact ⟨h0, hZp 0 h0⟩
    | succ t ih =>
      have h1 : ∀ i y', 0 < D (t + 1) i y' := fun i y' => by
        rw [hD]; exact div_pos (mul_pos (ih.1 i y') (Real.exp_pos _)) ih.2
      exact ⟨h1, hZp _ h1⟩
  -- closed form of the weights
  have hclosed : ∀ t i y', D t i y' =
      Real.exp (-(Ys i y' * ∑ s ∈ range t, α s * h s i y')) /
        ((m : ℝ) * k' * ∏ s ∈ range t, Z s) := by
    intro t
    induction t with
    | zero => intro i y'; simp [hD0]
    | succ t ih =>
      intro i y'
      rw [hD, ih, sum_range_succ, prod_range_succ]
      have hZt := (hpos t).2
      have hP : 0 < ∏ s ∈ range t, Z s := prod_pos (fun s _ => (hpos s).2)
      have hexp : Real.exp (-(Ys i y' * (∑ s ∈ range t, α s * h s i y' + α t * h t i y'))) =
          Real.exp (-(Ys i y' * ∑ s ∈ range t, α s * h s i y')) *
            Real.exp (-(α t * Ys i y' * h t i y')) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      simp only [hYs]
      field_simp
  -- the weights always sum to one
  have hsum1 : ∀ t, ∑ i, ∑ y', D t i y' = 1 := by
    intro t
    induction t with
    | zero =>
      simp only [hD0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    | succ t ih =>
      simp_rw [hD, ← sum_div]
      rw [← hZ, div_self (hpos t).2.ne']
  -- the exponential loss equals m k' ∏ Z_t
  set P := ∏ t ∈ range T, Z t with hPdef
  have hP : 0 < P := prod_pos (fun s _ => (hpos s).2)
  set g : Fin m → ℝ := fun i => ∑ y', Real.exp (-(Ys i y' * f i y')) with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hE : ∑ i, g i = m * k' * P := by
    have : ∀ i y', Real.exp (-(Ys i y' * f i y')) = D T i y' * ((m : ℝ) * k' * P) := by
      intro i y'
      rw [hclosed T i y', ← hPdef]
      field_simp
      rfl
    simp only [hg, this, ← sum_mul, hsum1 T, one_mul]
  -- counting lemma
  have hcount : ∀ (s : Finset (Fin m)) (c : ℝ), (∀ i ∈ s, c ≤ g i) →
      (s.card : ℝ) * c ≤ m * k' * P := by
    intro s c hc
    have h1 := Finset.card_nsmul_le_sum s g c hc
    rw [nsmul_eq_mul] at h1
    rw [← hE]
    exact h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => hg0 i))
  refine ⟨?_, ?_⟩
  · -- Variant 1
    have tri : ∀ A B C : Finset (Fin k'), (((A \ C) ∪ (C \ A)).card : ℝ) ≤
        ((B \ A) ∪ (A \ B)).card + ((B \ C) ∪ (C \ B)).card := by
      intro A B C
      have h1 : (A \ C) ∪ (C \ A) ⊆ ((B \ A) ∪ (A \ B)) ∪ ((B \ C) ∪ (C \ B)) := by
        intro x hx
        simp only [mem_union, mem_sdiff] at hx ⊢
        tauto
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    have hcard : ∀ i, ((((H i \ code (y i)) ∪ (code (y i) \ H i)).card : ℕ) : ℝ) ≤ g i := by
      intro i
      rw [Finset.cast_card]
      refine le_trans (b := ∑ y' ∈ (H i \ code (y i)) ∪ (code (y i) \ H i),
        Real.exp (-(Ys i y' * f i y'))) ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (Real.exp_pos _).le))
      refine sum_le_sum (fun y' hy' => ?_)
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.2
      simp only [H, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hy'
      simp only [hYs]
      rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_neg h2]; linarith
      · rw [if_pos h1]; push Not at h2; linarith
    have hc : ∀ i ∈ univ.filter (fun i => ∃ l, l ≠ y i ∧
        ((H i \ code l) ∪ (code l \ H i)).card ≤
          ((H i \ code (y i)) ∪ (code (y i) \ H i)).card), ρ / 2 ≤ g i := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨l, hl, hle⟩ := hi
      have h1 := hcode l (y i) hl
      have h2 := tri (code l) (H i) (code (y i))
      have h3 : (((H i \ code l) ∪ (code l \ H i)).card : ℝ) ≤
          ((H i \ code (y i)) ∪ (code (y i) \ H i)).card := by exact_mod_cast hle
      have h4 := hcard i
      linarith
    have := hcount _ _ hc
    rw [div_le_iff₀ hmR, show 2 * (k' : ℝ) / ρ * P * m = (2 * (m * k' * P)) / ρ by ring,
      le_div_iff₀ hρ]
    linarith
  · -- Variant 2
    have hc : ∀ i ∈ univ.filter (fun i => ∃ l, l ≠ y i ∧
        ∑ y', Real.exp (-((if y' ∈ code l then 1 else -1) * f i y')) ≤
          ∑ y', Real.exp (-((if y' ∈ code (y i) then 1 else -1) * f i y'))), ρ ≤ g i := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨l, hl, hle⟩ := hi
      set S := (code (y i) \ code l) ∪ (code l \ code (y i)) with hS
      set w : Fin k' → ℝ := fun y' => Real.exp (-(Ys i y' * f i y')) with hw
      set e : Fin k' → ℝ :=
        fun y' => Real.exp (-((if y' ∈ code l then 1 else -1) * f i y')) with he
      have hin : ∀ y' ∈ S, w y' * e y' = 1 := by
        intro y' hy'
        simp only [hS, mem_union, mem_sdiff] at hy'
        simp only [hw, he, hYs, ← Real.exp_add]
        rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, if_neg h2]; norm_num
        · rw [if_neg h2, if_pos h1]; norm_num
      have hout : ∀ y' ∈ Sᶜ, e y' = w y' := by
        intro y' hy'
        simp only [hS, mem_compl, mem_union, mem_sdiff, not_or, not_and, not_not] at hy'
        simp only [hw, he, hYs]
        by_cases h1 : y' ∈ code (y i)
        · rw [if_pos h1, if_pos (hy'.1 h1)]
        · have h2 : y' ∉ code l := fun h => h1 (hy'.2 h)
          rw [if_neg h1, if_neg h2]
      have hle' : ∑ y', e y' ≤ ∑ y', w y' := hle
      rw [← sum_add_sum_compl S, ← sum_add_sum_compl S (f := w),
        sum_congr rfl hout] at hle'
      have hSle : ∑ y' ∈ S, e y' ≤ ∑ y' ∈ S, w y' := by linarith
      have htwo : ∀ y' ∈ S, 2 ≤ w y' + e y' := by
        intro y' hy'
        have hwp : 0 < w y' := Real.exp_pos _
        have hep : 0 < e y' := Real.exp_pos _
        nlinarith [sq_nonneg (w y' - e y'), hin y' hy']
      have hS2 : 2 * (S.card : ℝ) ≤ ∑ y' ∈ S, (w y' + e y') := by
        rw [Finset.cast_card, mul_sum]
        exact sum_le_sum (fun y' hy' => by linarith [htwo y' hy'])
      rw [sum_add_distrib] at hS2
      have hρS := hcode (y i) l (Ne.symm hl)
      have hwS : ∑ y' ∈ S, w y' ≤ g i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
      linarith
    have := hcount _ _ hc
    rw [div_le_iff₀ hmR, show (k' : ℝ) / ρ * P * m = (m * k' * P) / ρ by ring,
      le_div_iff₀ hρ]
    linarith
