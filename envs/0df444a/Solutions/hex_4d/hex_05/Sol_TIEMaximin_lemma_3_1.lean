-- Prove2me | solution 1 for TIEMaximin.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:32:49.12791+00:00
-- url     : https://prove2.me/submissions/215ba2f0-aec9-46b5-adde-b275e5a48ff3

import Mathlib
import Definitions.hex_7d.hex_a3.Def_TIEMaximin_Basic
import Definitions.hex_3b.hex_ff.Def_TIEMaximin_Rule

open Finset TIEMaximin

private lemma rank_lt_of_before {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (g g' : Fin m)
    (h : v i g < v i g' ∨ (v i g' = v i g ∧ g' < g)) : rankV v i g' < rankV v i g := by
  unfold rankV
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨g', ?_, ?_⟩
    · simpa using h
    · simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases h with h | ⟨h1, h2⟩ <;> rcases hx with hx | ⟨hx1, hx2⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨by linarith, lt_trans hx2 h2⟩

private lemma rank_inj {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) :
    Function.Injective (rankV v i) := by
  intro g g' hgg
  by_contra hne
  rcases lt_trichotomy (v i g) (v i g') with h | h | h
  · exact absurd hgg (ne_of_gt (rank_lt_of_before v i g g' (Or.inl h)))
  · rcases lt_or_gt_of_ne hne with h2 | h2
    · exact absurd hgg (ne_of_lt (rank_lt_of_before v i g' g (Or.inr ⟨h, h2⟩)))
    · exact absurd hgg (ne_of_gt (rank_lt_of_before v i g g' (Or.inr ⟨h.symm, h2⟩)))
  · exact absurd hgg (ne_of_lt (rank_lt_of_before v i g' g (Or.inl h)))

private lemma rank_lt {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (g : Fin m) :
    rankV v i g < m := by
  unfold rankV
  calc _ < (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨g, Finset.mem_univ _, by simp⟩
    _ = m := by simp

private lemma image_rank {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) :
    (Finset.univ : Finset (Fin m)).image (rankV v i) = Finset.range m := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (rank_lt v i g)
  · rw [Finset.card_image_of_injective _ (rank_inj v i)]; simp

private lemma card_topSet {n m : ℕ} (hnm : n ≤ m) (v : Fin n → Fin m → ℝ) (i : Fin n) :
    (topSet v i).card = n - 1 := by
  have h1 : (topSet v i).image (rankV v i) = (Finset.range m).filter (· < n - 1) := by
    rw [← image_rank v i]
    ext k
    simp only [topSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, rfl⟩, hg⟩
    · rintro ⟨⟨g, rfl⟩, hg⟩; exact ⟨g, hg, rfl⟩
  rw [← Finset.card_image_of_injective _ (rank_inj v i), h1]
  have : (Finset.range m).filter (· < n - 1) = Finset.range (n - 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

private lemma sum_others {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (g : Fin m) :
    (∑ j with j ≠ i, if g ∈ topSet v j then (1 : ℝ) else 0) =
      (nom v g : ℝ) - if g ∈ topSet v i then 1 else 0 := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j => j ≠ i)
    (fun j => if g ∈ topSet v j then (1 : ℝ) else 0)
  have h2 : (∑ j with ¬ j ≠ i, if g ∈ topSet v j then (1 : ℝ) else 0) =
      if g ∈ topSet v i then 1 else 0 := by
    have : (Finset.univ.filter fun j : Fin n => ¬ j ≠ i) = {i} := by ext j; simp
    rw [this, Finset.sum_singleton]
  have h3 : (∑ j, if g ∈ topSet v j then (1 : ℝ) else 0) = (nom v g : ℝ) := by
    rw [Finset.sum_boole]; rfl
  linarith

private lemma xRule_eq {n m : ℕ} (hn : 2 ≤ n) (v : Fin n → Fin m → ℝ) (i : Fin n) (g : Fin m) :
    xRule v i g = ((n : ℝ) - 1 + n * (if g ∈ topSet v i then 1 else 0) - (nom v g : ℝ)) /
      ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold xRule
  rw [sum_others]
  field_simp
  ring

theorem solution {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) (v : Fin n → Fin m → ℝ) (hv : Nonneg v) :
    (∀ i g, g ∈ topSet v i →
      xRule v i g = (2 * (n : ℝ) - 1 - (nom v g : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) ∧
      1 / (n : ℝ) ≤ xRule v i g ∧ xRule v i g ≤ 2 / (n : ℝ)) ∧
    (∀ i g, g ∉ topSet v i →
      xRule v i g = ((n : ℝ) - 1 - (nom v g : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) ∧
      0 ≤ xRule v i g ∧ xRule v i g ≤ 1 / (n : ℝ)) ∧
    (∀ g, ∑ i, xRule v i g = 1) ∧
    ∑ g, nom v g = n * (n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have nom_le : ∀ g, nom v g ≤ n := fun g => by
    unfold nom; exact (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i g hg
    have hf1 : 1 ≤ nom v g := by
      unfold nom; exact Finset.card_pos.mpr ⟨i, by simpa using hg⟩
    have hf1' : (1 : ℝ) ≤ nom v g := by exact_mod_cast hf1
    have hfn : (nom v g : ℝ) ≤ n := by exact_mod_cast nom_le g
    have hx : xRule v i g = (2 * (n : ℝ) - 1 - (nom v g : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [xRule_eq hn, if_pos hg]; ring_nf
    refine ⟨hx, ?_, ?_⟩
    · rw [hx, div_le_div_iff₀ hn0 hpos]; nlinarith
    · rw [hx, div_le_div_iff₀ hpos hn0]; nlinarith
  · intro i g hg
    have hfn : nom v g ≤ n - 1 := by
      unfold nom
      calc _ ≤ ((Finset.univ : Finset (Fin n)).erase i).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hg hj, Finset.mem_univ _⟩
        _ = n - 1 := by simp
    have hfn' : (nom v g : ℝ) ≤ n - 1 := by
      have : nom v g + 1 ≤ n := by omega
      have : ((nom v g + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this; linarith
    have hf0 : (0 : ℝ) ≤ nom v g := Nat.cast_nonneg _
    have hx : xRule v i g = ((n : ℝ) - 1 - (nom v g : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [xRule_eq hn, if_neg hg]; ring_nf
    refine ⟨hx, ?_, ?_⟩
    · rw [hx]; apply div_nonneg <;> linarith
    · rw [hx, div_le_div_iff₀ hpos hn0]; nlinarith
  · intro g
    simp_rw [xRule_eq hn]
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (n : ℝ) * ((n : ℝ) - 1) + n * (nom v g : ℝ) - n * (nom v g : ℝ) = _
    ring
  · have h : ∀ g, nom v g = ∑ i, if g ∈ topSet v i then 1 else 0 := fun g => by
      unfold nom; rw [Finset.sum_boole]; simp
    simp_rw [h]
    rw [Finset.sum_comm]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, card_topSet hnm,
      Nat.cast_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
