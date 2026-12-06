-- Prove2me | solution 1 for FocusSetRB.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:31:08.101953+00:00
-- url     : https://prove2.me/submissions/83fbbf3b-1244-4a3f-96a5-fc000505dbd2

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_06.hex_58.Def_FocusSetRB_IsSetExpansionSelector
import Theorems.hex_fb.hex_f4.Thm_FocusSetRB_lemma_2

open FocusSetRB Finset

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma beta_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < beta α :=
  lt_min hα0 (by linarith)

private lemma beta_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : beta α ≤ 1 := by
  unfold beta
  linarith [min_le_left α (1 - α)]

private lemma muStar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) :
    0 ≤ muStar y s :=
  add_nonneg (hy0 s false) (hy0 s true)

private lemma muStar_sum_one {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : ∑ s : S, muStar y s = 1 := by
  simpa [muStar, Fintype.sum_bool, add_comm] using hF.2.2.1

private lemma frac_insert {N : ℕ} {D : Finset (Fin N)} {i : Fin N} (hi : i ∉ D) :
    frac (insert i D) = frac D + 1 / (N : ℝ) := by
  simp [frac, Finset.card_insert_of_notMem hi, add_div]

private lemma scaledCount_insert {N : ℕ} (x : Fin N → S) {D : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ D) (s : S) :
    scaledCount x (insert i D) s =
      scaledCount x D s + if x i = s then 1 / (N : ℝ) else 0 := by
  unfold scaledCount
  rw [Finset.filter_insert]
  split_ifs with h
  · have hi' : i ∉ D.filter (fun j => x j = s) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_notMem hi']
    push_cast
    ring
  · ring

private lemma l1Dev_insert_le {N : ℕ} (hN : 1 ≤ N) {M : SingleArmMDP S} {α : ℝ}
    {y : S → Bool → ℝ} (hF : LPFeasible M α y) (x : Fin N → S)
    {D : Finset (Fin N)} {i : Fin N} (hi : i ∉ D) :
    l1Dev y x (insert i D) ≤ l1Dev y x D + 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ s : S,
      |scaledCount x (insert i D) s - frac (insert i D) * muStar y s| ≤
        |scaledCount x D s - frac D * muStar y s| +
          ((if x i = s then 1 / (N : ℝ) else 0) + 1 / (N : ℝ) * muStar y s) := by
    intro s
    rw [scaledCount_insert x hi s, frac_insert hi]
    have hsplit :
        scaledCount x D s + (if x i = s then 1 / (N : ℝ) else 0) -
            (frac D + 1 / (N : ℝ)) * muStar y s =
          (scaledCount x D s - frac D * muStar y s) +
            ((if x i = s then 1 / (N : ℝ) else 0) - 1 / (N : ℝ) * muStar y s) := by ring
    rw [hsplit]
    have htri := abs_add_le (scaledCount x D s - frac D * muStar y s)
      ((if x i = s then 1 / (N : ℝ) else 0) - 1 / (N : ℝ) * muStar y s)
    have htri2 := abs_sub (if x i = s then 1 / (N : ℝ) else 0) (1 / (N : ℝ) * muStar y s)
    have h1 : 0 ≤ (if x i = s then 1 / (N : ℝ) else 0) := by
      split_ifs <;> positivity
    have h2 : 0 ≤ 1 / (N : ℝ) * muStar y s :=
      mul_nonneg (by positivity) (muStar_nonneg hF.2.2.2 s)
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at htri2
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hterm s)
  unfold l1Dev
  calc ∑ s : S, |scaledCount x (insert i D) s - frac (insert i D) * muStar y s|
      ≤ ∑ s : S, (|scaledCount x D s - frac D * muStar y s| +
          ((if x i = s then 1 / (N : ℝ) else 0) + 1 / (N : ℝ) * muStar y s)) := hsum
    _ = (∑ s : S, |scaledCount x D s - frac D * muStar y s|) +
        (∑ s : S, if x i = s then 1 / (N : ℝ) else 0) +
        (∑ s : S, 1 / (N : ℝ) * muStar y s) := by
          simp only [Finset.sum_add_distrib, add_assoc]
    _ = l1Dev y x D + 1 / (N : ℝ) + 1 / (N : ℝ) * ∑ s : S, muStar y s := by
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ (x i)), ← Finset.mul_sum]
          rfl
    _ = l1Dev y x D + 2 / (N : ℝ) := by
          rw [muStar_sum_one hF]
          ring

private lemma slack_insert_ge {N : ℕ} (hN : 1 ≤ N) {M : SingleArmMDP S} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {y : S → Bool → ℝ} (hF : LPFeasible M α y)
    (x : Fin N → S) {D : Finset (Fin N)} {i : Fin N} (hi : i ∉ D) :
    slack α y x D - 2 / (N : ℝ) ≤ slack α y x (insert i D) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hβ1 : beta α ≤ 1 := beta_le_one hα0 hα1
  have hl1 := l1Dev_insert_le hN hF x hi
  unfold slack
  rw [frac_insert hi]
  have hβdiv : beta α / (N : ℝ) ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right hβ1 hNpos.le
  have hexp : beta α * (1 - (frac D + 1 / (N : ℝ))) = beta α * (1 - frac D) - beta α / (N : ℝ) := by
    ring
  have h2N : (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
  linarith

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N : ℕ} (hN : 1 ≤ N)
    (sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hsel : IsSetExpansionSelector α y sel)
    (x : Fin N → S) (Dprev D : Finset (Fin N)) (hD : 0 < sel x Dprev D) :
    1 - frac D ≤ Real.sqrt (Fintype.card S) / beta α * hW M y x D + 2 / (beta α * N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hβ0 : 0 < beta α := beta_pos hα0 hα1
  have hl1_nn : 0 ≤ l1Dev y x D := Finset.sum_nonneg fun s _ => abs_nonneg _
  have hslack_le : slack α y x D ≤ 2 / (N : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hselD := hsel.2 x Dprev D hD
    by_cases hprev : 0 < slack α y x Dprev
    · obtain ⟨hsub, _, hmax⟩ := hselD.1 hprev
      have hfrac_lt : frac D < 1 := by
        unfold slack at hgt
        have hpos : 0 < beta α * (1 - frac D) := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hNpos]
        have h1 : 0 < 1 - frac D := (mul_pos_iff_of_pos_left hβ0).mp hpos
        linarith
      have hcard_lt : D.card < N := by
        unfold frac at hfrac_lt
        have hlt : (D.card : ℝ) < N := by
          have := (div_lt_one hNpos).mp hfrac_lt
          exact this
        exact_mod_cast hlt
      have hne : (Finset.univ \ D).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsubu : Finset.univ ⊆ D := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : Fintype.card (Fin N) ≤ D.card := Finset.card_le_card hsubu
        simp only [Fintype.card_fin] at hle
        omega
      obtain ⟨i, hi⟩ := hne
      have hi_not : i ∉ D := (Finset.mem_sdiff.mp hi).2
      have hslack_ins : 0 ≤ slack α y x (insert i D) := by
        linarith [slack_insert_ge hN hα0 hα1 hy.1 x hi_not]
      have hle_card := hmax (insert i D) (hsub.trans (Finset.subset_insert i D)) hslack_ins
      rw [Finset.card_insert_of_notMem hi_not] at hle_card
      omega
    · obtain ⟨hsub, _, hmax⟩ := hselD.2 hprev
      have hne_eq : D ≠ Dprev := by
        intro heq
        subst heq
        have h2pos : (0 : ℝ) < 2 / (N : ℝ) := div_pos (by norm_num) hNpos
        linarith
      have hne : (Dprev \ D).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub2 : Dprev ⊆ D := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact hne_eq (Finset.Subset.antisymm hsub hsub2)
      obtain ⟨i, hi⟩ := hne
      have hi_prev : i ∈ Dprev := (Finset.mem_sdiff.mp hi).1
      have hi_not : i ∉ D := (Finset.mem_sdiff.mp hi).2
      have hslack_ins : 0 ≤ slack α y x (insert i D) := by
        linarith [slack_insert_ge hN hα0 hα1 hy.1 x hi_not]
      have hle_card := hmax (insert i D) (Finset.insert_subset hi_prev hsub) hslack_ins
      rw [Finset.card_insert_of_notMem hi_not] at hle_card
      omega
  have hdist := (lemma_2 M hα0 hα1 hy hU hN x D D Subset.rfl).2.1
  have hSpos : (0 : ℝ) < Real.sqrt (Fintype.card S) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hl1_le : l1Dev y x D ≤ Real.sqrt (Fintype.card S) * hW M y x D := by
    have hmul := mul_le_mul_of_nonneg_left hdist hSpos.le
    have hcancel : Real.sqrt (Fintype.card S) * (1 / Real.sqrt (Fintype.card S) * l1Dev y x D) =
        l1Dev y x D := by
      field_simp [hSpos.ne']
    linarith
  unfold slack at hslack_le
  have hstep : beta α * (1 - frac D) ≤ Real.sqrt (Fintype.card S) * hW M y x D + 2 / (N : ℝ) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hstep hβ0.le
  have hLHS : beta α * (1 - frac D) / beta α = 1 - frac D := by
    field_simp [hβ0.ne']
  have hRHS : (Real.sqrt (Fintype.card S) * hW M y x D + 2 / (N : ℝ)) / beta α =
      Real.sqrt (Fintype.card S) / beta α * hW M y x D + 2 / (beta α * N) := by
    field_simp [hβ0.ne', hNpos.ne']
  linarith
