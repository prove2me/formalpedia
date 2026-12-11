-- Prove2me | solution 1 for SilverRateLB.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T02:06:22.549679+00:00
-- url     : https://prove2.me/submissions/57bb3249-3f78-48f1-8a4d-1a3805f29d2e

import Definitions.hex_4c.hex_54.Def_SilverRateLB_V
import Mathlib

set_option autoImplicit false

namespace Lane170Silver

open Finset SilverRateLB

theorem sortedLE_map_add (l : List ℕ) (hl : l.SortedLE) (t : ℕ) : (l.map (· + t)).SortedLE := by
  rw [List.sortedLE_iff_pairwise] at hl ⊢
  exact hl.map (f := (· + t)) (fun a b hab => by omega)
theorem sortedLE_append {l₁ l₂ : List ℕ} (h1 : l₁.SortedLE) (h2 : l₂.SortedLE) (hcross : ∀ a ∈ l₁, ∀ b ∈ l₂, a ≤ b) :
    (l₁ ++ l₂).SortedLE := by
  rw [List.sortedLE_iff_pairwise] at h1 h2 ⊢
  rw [List.pairwise_append]
  exact ⟨h1, h2, fun a ha b hb => hcross a ha b hb⟩
example (t : ℕ) : ([t] : List ℕ).SortedLE := by
  rw [List.sortedLE_iff_pairwise]; simp
theorem sort_glue {T1 T2 : Finset ℕ} {t : ℕ} (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) :
    sort (T1 ∪ insert t (T2.image (· + t))) (· ≤ ·) =
      sort T1 (· ≤ ·) ++ [t] ++ (sort T2 (· ≤ ·)).map (· + t) := by
  have hmem1 : ∀ a ∈ sort T1 (· ≤ ·), a < t := by
    intro a ha; exact h1 a ((Finset.mem_sort (· ≤ ·)).mp ha)
  have hmem2 : ∀ a ∈ (sort T2 (· ≤ ·)).map (· + t), t < a := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
    have hb2 : b ∈ T2 := (Finset.mem_sort (· ≤ ·)).mp hb
    have := hT2 b hb2; omega
  have hND : (sort T1 (· ≤ ·) ++ [t] ++ (sort T2 (· ≤ ·)).map (· + t)).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨Finset.sort_nodup _ _, List.nodup_singleton _, ?_⟩, (Finset.sort_nodup _ _).map (fun x y h => by omega), ?_⟩
    · intro a ha b hb hab; simp only [List.mem_singleton] at hb; subst hb; subst hab; exact (lt_irrefl _ (hmem1 a ha)).elim
    · intro a ha b hb hab
      have ha_le : a ≤ t := by
        rw [List.mem_append] at ha; rcases ha with ha | ha
        · exact le_of_lt (hmem1 a ha)
        · rw [List.mem_singleton] at ha; subst ha; exact le_refl _
      have hb_gt := hmem2 b hb; omega
  have hSortedRHS : (sort T1 (· ≤ ·) ++ [t] ++ (sort T2 (· ≤ ·)).map (· + t)).SortedLE := by
    apply sortedLE_append
    · apply sortedLE_append (Finset.sortedLT_sort T1).sortedLE (by rw [List.sortedLE_iff_pairwise]; simp)
      intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; exact le_of_lt (hmem1 a ha)
    · exact sortedLE_map_add _ (Finset.sortedLT_sort T2).sortedLE t
    · intro a ha b hb
      rw [List.mem_append] at ha; rcases ha with ha | ha
      · exact le_trans (le_of_lt (hmem1 a ha)) (le_of_lt (hmem2 b hb))
      · rw [List.mem_singleton] at ha; subst ha; exact le_of_lt (hmem2 b hb)
  apply List.Perm.eq_of_sortedLE (Finset.sortedLT_sort _).sortedLE hSortedRHS
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hND]
  intro a
  simp only [Finset.mem_sort (· ≤ ·), Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    List.mem_append, List.mem_singleton, List.mem_map]
  tauto
theorem sum_Ioo_range (f : ℕ → ℝ) (a b : ℕ) :
    ∑ s ∈ Finset.Ioo a b, f s = ∑ s ∈ Finset.range (b-(a+1)), f (a+1+s) := by
  have h : Finset.Ioo a b = Finset.Ico (a+1) b := by ext x; simp
  rw [h, Finset.sum_Ico_eq_sum_range]
theorem prod_Icc_range (f : ℕ → ℝ) (a b : ℕ) :
    ∏ s ∈ Finset.Icc a b, f s = ∏ s ∈ Finset.range (b+1-a), f (a+s) := by
  have h : Finset.Icc a b = Finset.Ico a (b+1) := by ext x; simp
  rw [h, Finset.prod_Ico_eq_prod_range]
theorem list_sum_range (H : List ℝ) : H.sum = ∑ s ∈ Finset.range H.length, H.getD s 0 := by
  induction H with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
theorem hAt_eq (H : List ℝ) (s : ℕ) (hs : 1 ≤ s) : hAt H s = H.getD (s-1) 0 := rfl
-- gapMass range form
theorem gapMass_range (H : List ℝ) (T : Finset ℕ) (i : ℕ) :
    gapMass H T i = ∑ s ∈ Finset.range (tIdx H T i - (tIdx H T (i-1) + 1)), hAt H (tIdx H T (i-1) + 1 + s) := by
  unfold gapMass
  rw [sum_Ioo_range]

-- hAt lemmas
theorem hAt_take {H : List ℝ} {t s : ℕ} (hs : s < t) (hs1 : 1 ≤ s) :
    hAt (H.take (t - 1)) s = hAt H s := by
  have hlen : (H.take (t - 1)).length = min (t - 1) H.length := List.length_take
  unfold hAt
  by_cases hlt : s - 1 < H.length
  · have h : s - 1 < (H.take (t - 1)).length := by
      rw [hlen]; exact (Nat.lt_min).2 ⟨by omega, hlt⟩
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ hlt, List.getElem_take]
  · have h : ¬ s - 1 < (H.take (t - 1)).length := by
      intro hh; apply hlt
      have h2 : s - 1 < min (t - 1) H.length := hlen ▸ hh
      exact lt_of_lt_of_le h2 (Nat.min_le_right _ _)
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h), List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

theorem hAt_drop (H : List ℝ) (t s : ℕ) (hs : 1 ≤ s) :
    hAt (H.drop t) s = hAt H (t + s) := by
  unfold hAt
  have h1 : t + (s - 1) = t + s - 1 := by omega
  by_cases hlt : s - 1 < (H.drop t).length
  · have h2 : t + s - 1 < H.length := by rw [List.length_drop] at hlt; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_drop]
    have h2' : t + (s - 1) < H.length := by omega
    rw [← h1, List.getD_eq_getElem _ _ h2']
  · have hle : H.length ≤ t + s - 1 := by rw [List.length_drop] at hlt; omega
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    rw [List.getD_eq_default _ _ hle]

theorem tIdx_zero' (H : List ℝ) (T : Finset ℕ) : tIdx H T 0 = 0 := by
  unfold tIdx; rw [if_pos rfl]

theorem tIdx_top (H : List ℝ) (T : Finset ℕ) : tIdx H T (T.card + 1) = H.length + 1 := by
  unfold tIdx
  rw [if_neg (by omega : T.card + 1 ≠ 0)]
  have hlen : (T.sort (· ≤ ·)).length = T.card := Finset.length_sort (· ≤ ·)
  have hle : (T.sort (· ≤ ·)).length ≤ T.card + 1 - 1 := by omega
  rw [List.getD_eq_default _ _ hle]

theorem tIdx_getD (H : List ℝ) (T : Finset ℕ) (i : ℕ) :
    tIdx H T i = if i = 0 then 0 else (T.sort (· ≤ ·)).getD (i - 1) (H.length + 1) := by
  unfold tIdx
  by_cases hi : i = 0
  · subst hi; simp
  · rw [if_neg hi]

theorem tIdx_of_le (H : List ℝ) (T : Finset ℕ) {i : ℕ} (hi : 1 ≤ i) (hcard : i ≤ T.card) :
    tIdx H T i = (T.sort (· ≤ ·)).getD (i - 1) (H.length + 1) := by
  rw [tIdx_getD, if_neg (by omega : i ≠ 0)]

-- sorted list L = sort T1 ++ [t] ++ map (+t) (sort T2); getD characterization
-- (proved inline in factorisation via getElem?_append lemmas)

theorem getD_append_left {l₁ l₂ : List ℕ} {n d : ℕ} (h : n < l₁.length) :
    (l₁ ++ l₂).getD n d = l₁.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getD_eq_getElem?_getD]

theorem getD_append_right {l₁ l₂ : List ℕ} {n d : ℕ} (h : l₁.length ≤ n) :
    (l₁ ++ l₂).getD n d = l₂.getD (n - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, List.getD_eq_getElem?_getD]

theorem card_glue (T1 T2 : Finset ℕ) (t : ℕ) (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) :
    (T1 ∪ insert t (T2.image (· + t))).card = T1.card + 1 + T2.card := by
  have hdisj1 : Disjoint T1 (insert t (T2.image (· + t))) := by
    rw [Finset.disjoint_left]
    intro a ha hmem
    simp only [Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h | ⟨b, hb, hba⟩
    · subst h; exact (lt_irrefl _ (h1 a ha)).elim
    · have h2 := h1 a ha; have h3 := hT2 b hb; omega
  have hdisj2 : t ∉ T2.image (· + t) := by
    simp only [Finset.mem_image]
    rintro ⟨b, hb, hba⟩
    have := hT2 b hb; omega
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hdisj2,
    Finset.card_image_of_injective _ (fun x y h => by omega)]
  omega

theorem tIdx_glue_left (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s)
    {i : ℕ} (hi : 1 ≤ i) (hcard : i ≤ T1.card) :
    tIdx H (T1 ∪ insert t (T2.image (· + t))) i = tIdx H T1 i := by
  have hs : sort (T1 ∪ insert t (T2.image (· + t))) (· ≤ ·) = sort T1 (· ≤ ·) ++ [t] ++ (sort T2 (· ≤ ·)).map (· + t) :=
    sort_glue h1 hT2
  rw [tIdx_getD, tIdx_getD, if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 0), hs]
  have hidx : i - 1 < (sort T1 (· ≤ ·)).length := by rw [Finset.length_sort]; omega
  rw [List.append_assoc, getD_append_left hidx]

theorem tIdx_glue_mid (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) :
    tIdx H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1) = t := by
  have hs : sort (T1 ∪ insert t (T2.image (· + t))) (· ≤ ·) = sort T1 (· ≤ ·) ++ [t] ++ (sort T2 (· ≤ ·)).map (· + t) :=
    sort_glue h1 hT2
  rw [tIdx_getD, if_neg (by omega : T1.card + 1 ≠ 0), hs, List.append_assoc]
  have hlen1 : (sort T1 (· ≤ ·)).length = T1.card := Finset.length_sort (· ≤ ·)
  have hidx : T1.card + 1 - 1 = (sort T1 (· ≤ ·)).length := by rw [hlen1]; omega
  rw [hidx, getD_append_right (le_refl _)]
  simp

theorem tIdx_glue_right (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length)
    {j : ℕ} (hj : 1 ≤ j) (hjcard : j ≤ T2.card) :
    tIdx H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + j) = t + tIdx (H.drop t) T2 j := by
  have hs : sort (T1 ∪ insert t (T2.image (· + t))) (· ≤ ·) = sort T1 (· ≤ ·) ++ [t] ++ (sort T2 (· ≤ ·)).map (· + t) :=
    sort_glue h1 hT2
  have hs2 : tIdx (H.drop t) T2 j = (sort T2 (· ≤ ·)).getD (j - 1) ((H.drop t).length + 1) := by
    rw [tIdx_getD, if_neg (by omega : j ≠ 0)]
  rw [tIdx_getD, if_neg (by omega : T1.card + 1 + j ≠ 0), hs, List.append_assoc, hs2]
  have hlen1 : (sort T1 (· ≤ ·)).length = T1.card := Finset.length_sort (· ≤ ·)
  have hidx : T1.card + 1 + j - 1 - (sort T1 (· ≤ ·)).length = 1 + (j - 1) := by rw [hlen1]; omega
  rw [getD_append_right (by rw [hlen1]; omega), hidx]
  rw [getD_append_right (by simp), show (1 + (j - 1)) - [t].length = j - 1 from by simp]
  by_cases hj1 : j - 1 < (sort T2 (· ≤ ·)).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj1,
      List.getD_eq_getElem _ _ hj1]
    simp [Nat.add_comm]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    have hnone : (sort T2 (· ≤ ·))[j - 1]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hj1)
    rw [hnone]
    simp only [Option.map_none, Option.getD_none]
    have hdef : (sort T2 (· ≤ ·)).getD (j - 1) ((H.drop t).length + 1) = (H.drop t).length + 1 :=
      List.getD_eq_default _ _ (Nat.le_of_not_lt hj1)
    rw [hdef]
    have hlen : (H.drop t).length = H.length - t := List.length_drop
    show H.length + 1 = t + ((H.drop t).length + 1)
    rw [hlen]
    omega

theorem tIdx_glue_top (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) :
    tIdx H (T1 ∪ insert t (T2.image (· + t))) ((T1 ∪ insert t (T2.image (· + t))).card + 1) = H.length + 1 :=
  tIdx_top H _

theorem tIdx_glue_prev_mid (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) :
    tIdx H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 - 1) = tIdx H T1 T1.card := by
  by_cases hne : T1.card = 0
  · have : T1.card + 1 - 1 = 0 := by omega
    rw [this, hne, tIdx_zero', tIdx_zero']
  · have hcard_glue : (T1 ∪ insert t (T2.image (· + t))).card = T1.card + 1 + T2.card :=
      card_glue T1 T2 t h1 hT2
    have h1le : 1 ≤ T1.card := by omega
    have heq : T1.card + 1 - 1 = T1.card := by omega
    rw [heq]
    exact tIdx_glue_left H T1 T2 t h1 hT2 h1le le_rfl

theorem getD_eq_of_lt {l : List ℕ} {n d₁ d₂ : ℕ} (h : n < l.length) :
    l.getD n d₁ = l.getD n d₂ := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

theorem tIdx_take (H : List ℝ) (T1 : Finset ℕ) (t : ℕ) {i : ℕ} (hi : 1 ≤ i) (hcard : i ≤ T1.card) :
    tIdx (H.take (t - 1)) T1 i = tIdx H T1 i := by
  rw [tIdx_getD, tIdx_getD, if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 0),
    getD_eq_of_lt (show i - 1 < (sort T1 (· ≤ ·)).length by rw [Finset.length_sort]; omega)]

theorem ckptStep_take (H : List ℝ) (T1 : Finset ℕ) (t : ℕ) {i : ℕ} (hi : 1 ≤ i) (hcard : i ≤ T1.card)
    (hsub : ∀ s ∈ T1, s < t) (hposT : ∀ s ∈ T1, 0 < s) :
    ckptStep (H.take (t - 1)) T1 i = ckptStep H T1 i := by
  unfold ckptStep
  rw [tIdx_take H T1 t hi hcard]
  have hmem : tIdx H T1 i ∈ T1 := by
    rw [tIdx_of_le H T1 hi hcard]
    have hlt : i - 1 < (sort T1 (· ≤ ·)).length := by rw [Finset.length_sort]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    have : (sort T1 (· ≤ ·))[i - 1]'hlt ∈ sort T1 (· ≤ ·) := List.getElem_mem _
    exact (Finset.mem_sort (· ≤ ·)).mp this
  have hlt_t : tIdx H T1 i < t := hsub _ hmem
  exact hAt_take hlt_t (by
    rw [tIdx_of_le H T1 hi hcard]
    have hlt : i - 1 < (sort T1 (· ≤ ·)).length := by rw [Finset.length_sort]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    have hmem2 : (sort T1 (· ≤ ·))[i - 1]'hlt ∈ T1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have heq0 : tIdx H T1 i = (sort T1 (· ≤ ·))[i - 1]'hlt := by
      rw [tIdx_of_le H T1 hi hcard, List.getD_eq_getElem _ _ hlt]
    exact hposT _ hmem2)

theorem gapMass_take_of_le (H : List ℝ) (T1 : Finset ℕ) (t : ℕ)
    {i : ℕ} (hi : 1 ≤ i) (hcard : i ≤ T1.card) (hsub : ∀ s ∈ T1, s < t)
    (hposT : ∀ s ∈ T1, 0 < s) :
    gapMass (H.take (t - 1)) T1 i = gapMass H T1 i := by
  have hmem_i : tIdx H T1 i ∈ T1 := by
    rw [tIdx_of_le H T1 hi hcard]
    have hlt : i - 1 < (sort T1 (· ≤ ·)).length := by rw [Finset.length_sort]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hlt_t : tIdx H T1 i < t := hsub _ hmem_i
  unfold gapMass
  have h1 : tIdx (H.take (t - 1)) T1 i = tIdx H T1 i := tIdx_take H T1 t hi hcard
  have h0 : tIdx (H.take (t - 1)) T1 (i - 1) = tIdx H T1 (i - 1) := by
    by_cases hi1 : i - 1 = 0
    · rw [hi1, tIdx_zero', tIdx_zero']
    · exact tIdx_take H T1 t (by omega) (by omega)
  rw [h1, h0, sum_Ioo_range, sum_Ioo_range]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  have hs_lt : tIdx H T1 (i - 1) + 1 + s < tIdx H T1 i := by omega
  have hs_lt_t : tIdx H T1 (i - 1) + 1 + s < t := lt_trans hs_lt hlt_t
  have hpos_s : 1 ≤ tIdx H T1 (i - 1) + 1 + s := by omega
  exact hAt_take hs_lt_t hpos_s
theorem gapMass_glue_mid_take (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length + 1) (ht1 : 1 ≤ t) :
    gapMass H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1) =
      gapMass (H.take (t - 1)) T1 (T1.card + 1) := by
  unfold gapMass
  have hprev_take : tIdx (H.take (t - 1)) T1 (T1.card + 1 - 1) = tIdx H T1 T1.card := by
    by_cases h0 : T1.card = 0
    · have e : T1.card + 1 - 1 = 0 := by omega
      rw [e, h0, tIdx_zero', tIdx_zero']
    · have e : T1.card + 1 - 1 = T1.card := by omega
      rw [e]
      exact tIdx_take H T1 t (by omega) le_rfl
  rw [tIdx_glue_mid H T1 T2 t h1 hT2, tIdx_glue_prev_mid H T1 T2 t h1 hT2,
    tIdx_top (H.take (t - 1)) T1, hprev_take]
  have hlen_take : (H.take (t - 1)).length + 1 = t := by
    rw [List.length_take]; omega
  rw [hlen_take]
  rw [sum_Ioo_range, sum_Ioo_range]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  have hs_lt : tIdx H T1 T1.card + 1 + s < t := by omega
  have hpos_s : 1 ≤ tIdx H T1 T1.card + 1 + s := by omega
  by_cases ht0 : t = 0
  · omega
  · exact (hAt_take hs_lt hpos_s).symm

theorem gapMass_glue_right (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length)
    {j : ℕ} (hj : 1 ≤ j) (hjcard : j ≤ T2.card) :
    gapMass H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + j) =
      gapMass (H.drop t) T2 j := by
  unfold gapMass
  have htop : tIdx H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + j) = t + tIdx (H.drop t) T2 j :=
    tIdx_glue_right H T1 T2 t h1 hT2 htH hj hjcard
  have hprev : tIdx H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + (j - 1)) =
      t + tIdx (H.drop t) T2 (j - 1) := by
    by_cases hj1 : j - 1 = 0
    · have hjj : j = 1 := by omega
      subst hjj
      have e : T1.card + 1 + (1 - 1) = T1.card + 1 := by omega
      rw [e, tIdx_glue_mid H T1 T2 t h1 hT2, tIdx_zero']
      simp
    · have e : T1.card + 1 + (j - 1) = T1.card + 1 + (j - 1) := rfl
      have := tIdx_glue_right H T1 T2 t h1 hT2 htH (j := j - 1) (by omega) (by omega)
      exact this
  have eidx : T1.card + 1 + j - 1 = T1.card + 1 + (j - 1) := by omega
  rw [htop, eidx, hprev, sum_Ioo_range, sum_Ioo_range]
  have hr : (t + tIdx (H.drop t) T2 j) - (t + tIdx (H.drop t) T2 (j - 1) + 1) =
      tIdx (H.drop t) T2 j - (tIdx (H.drop t) T2 (j - 1) + 1) := by
    show (t + tIdx (H.drop t) T2 j) - (t + tIdx (H.drop t) T2 (j - 1) + 1) = _
    omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro s _
  have heq := hAt_drop H t (tIdx (H.drop t) T2 (j - 1) + 1 + s) (by omega)
  rw [heq]
  congr 1
  omega

theorem gapMass_glue_top (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length) :
    gapMass H (T1 ∪ insert t (T2.image (· + t)))
        ((T1 ∪ insert t (T2.image (· + t))).card + 1) =
      gapMass (H.drop t) T2 (T2.card + 1) := by
  unfold gapMass
  have hcard_glue : (T1 ∪ insert t (T2.image (· + t))).card = T1.card + 1 + T2.card :=
    card_glue T1 T2 t h1 hT2
  rw [tIdx_top, tIdx_top]
  have hprev : tIdx H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + T2.card) =
      t + tIdx (H.drop t) T2 T2.card := by
    by_cases h0 : T2.card = 0
    · have e : T1.card + 1 + T2.card = T1.card + 1 := by omega
      rw [e, tIdx_glue_mid H T1 T2 t h1 hT2, h0, tIdx_zero']
      simp
    · have := tIdx_glue_right H T1 T2 t h1 hT2 htH (j := T2.card) (by omega) le_rfl
      exact this
  have eidx : (T1 ∪ insert t (T2.image (· + t))).card + 1 - 1 = T1.card + 1 + T2.card := by rw [hcard_glue]; omega
  have hlen : (H.drop t).length = H.length - t := List.length_drop
  rw [eidx, hprev, sum_Ioo_range, sum_Ioo_range]
  have hr : H.length + 1 - (t + tIdx (H.drop t) T2 T2.card + 1) =
      (H.drop t).length + 1 - (tIdx (H.drop t) T2 (T2.card + 1 - 1) + 1) := by
    have e : T2.card + 1 - 1 = T2.card := by omega
    rw [hlen, e]; omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro s _
  have heq := hAt_drop H t (tIdx (H.drop t) T2 (T2.card + 1 - 1) + 1 + s) (by omega)
  rw [heq]
  have e : T2.card + 1 - 1 = T2.card := by omega
  rw [e]
  congr 1
  omega
theorem ckptStep_glue_mid (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) :
    ckptStep H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1) = hAt H t := by
  unfold ckptStep
  rw [tIdx_glue_mid H T1 T2 t h1 hT2]

theorem ckptStep_glue_right (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length)
    {j : ℕ} (hj : 1 ≤ j) (hjcard : j ≤ T2.card) :
    ckptStep H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + j) =
      ckptStep (H.drop t) T2 j := by
  unfold ckptStep
  rw [tIdx_glue_right H T1 T2 t h1 hT2 htH hj hjcard]
  have heq := hAt_drop H t (tIdx (H.drop t) T2 j) (by
    by_cases hj0 : j = 0
    · omega
    · have hmem : tIdx (H.drop t) T2 j ∈ T2 := by
        rw [tIdx_of_le _ _ hj hjcard]
        have hlt : j - 1 < (sort T2 (· ≤ ·)).length := by rw [Finset.length_sort]; omega
        rw [List.getD_eq_getElem _ _ hlt]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hpos : 1 ≤ tIdx (H.drop t) T2 j := by
        by_cases h0 : tIdx (H.drop t) T2 j = 0
        · rw [h0] at hmem; have := hT2 0 hmem; omega
        · omega
      exact hpos)
  rw [heq]

theorem gapMass_empty_one (H : List ℝ) : gapMass H ∅ 1 = H.sum := by
  unfold gapMass
  have e : (1 : ℕ) - 1 = 0 := by omega
  rw [e, tIdx_zero']
  have h3 : tIdx H ∅ 1 = H.length + 1 := by
    have htop := tIdx_top H (∅ : Finset ℕ)
    simpa using htop
  rw [h3, sum_Ioo_range]
  have h4 : (H.length + 1) - (0 + 1) = H.length := by omega
  rw [h4, show (∑ s ∈ Finset.range H.length, hAt H (0 + 1 + s)) =
      ∑ s ∈ Finset.range H.length, H.getD s 0 from by
      apply Finset.sum_congr rfl; intro s _; simp [hAt]]
  exact (list_sum_range H).symm

theorem gapMass_glue_left (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s)
    {i : ℕ} (hi : 1 ≤ i) (hcard : i ≤ T1.card) (hposT : ∀ s ∈ T1, 0 < s) :
    gapMass H (T1 ∪ insert t (T2.image (· + t))) i = gapMass H T1 i := by
  unfold gapMass
  rw [tIdx_glue_left H T1 T2 t h1 hT2 hi hcard]
  have h0 : tIdx H (T1 ∪ insert t (T2.image (· + t))) (i - 1) = tIdx H T1 (i - 1) := by
    by_cases hi1 : i - 1 = 0
    · rw [hi1, tIdx_zero', tIdx_zero']
    · exact tIdx_glue_left H T1 T2 t h1 hT2 (by omega) (by omega)
  rw [h0]

theorem prod_split (f : ℕ → ℝ) (n m : ℕ) : ∏ i ∈ Finset.Icc 1 (n + 1 + m), f i =
    (∏ i ∈ Finset.Icc 1 n, f i) * f (n + 1) * ∏ j ∈ Finset.Icc 1 m, f (n + 1 + j) := by
  rw [prod_Icc_range, prod_Icc_range, prod_Icc_range]
  have e1 : n + 1 + m + 1 - 1 = n + (1 + m) := by omega
  have e2 : n + 1 - 1 = n := by omega
  have e3 : m + 1 - 1 = m := by omega
  rw [e1, e2, e3]
  rw [Finset.prod_range_add (fun s => f (1 + s)) n (1 + m),
    Finset.prod_range_add (fun s => f (1 + (n + s))) 1 m]
  simp only [Finset.prod_range_one]
  have : f (1 + (n + 0)) = f (n + 1) := by congr 1; omega
  rw [this]
  have e5 : (∏ x ∈ Finset.range m, f (1 + (n + (1 + x)))) = ∏ x ∈ Finset.range m, f (n + 1 + (1 + x)) := by
    apply Finset.prod_congr rfl
    intro s _
    congr 1
    omega
  rw [e5]
  ring

theorem cost_factor (a c Λ : ℝ) (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length) (ht1 : 1 ≤ t)
    (hposT : ∀ s ∈ T1, 0 < s) (hht : 2 < hAt H t) :
    ckptCost a c Λ H (T1 ∪ insert t (T2.image (· + t))) =
      ckptCost a c a (H.take (t - 1)) T1 * ckptCost a c Λ (H.drop t) T2 / (hAt H t - 2) := by
  have hcard_glue : (T1 ∪ insert t (T2.image (· + t))).card = T1.card + 1 + T2.card :=
    card_glue T1 T2 t h1 hT2
  unfold ckptCost
  rw [hcard_glue]
  -- final factors
  have hfinal : (c * (Λ + gapMass H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + T2.card + 1))) =
      c * (Λ + gapMass (H.drop t) T2 (T2.card + 1)) := by
    congr 2
    rw [show T1.card + 1 + T2.card + 1 = (T1 ∪ insert t (T2.image (· + t))).card + 1 by rw [hcard_glue]]
    exact gapMass_glue_top H T1 T2 t h1 hT2 htH
  rw [hfinal]
  set F : ℕ → ℝ := fun i => c * (a + gapMass H (T1 ∪ insert t (T2.image (· + t))) i) /
      (ckptStep H (T1 ∪ insert t (T2.image (· + t))) i - 2) with hF
  rw [prod_split]
  -- three factor groups
  have hleft : (∏ i ∈ Finset.Icc 1 T1.card, (c * (a + gapMass H (T1 ∪ insert t (T2.image (· + t))) i) /
        (ckptStep H (T1 ∪ insert t (T2.image (· + t))) i - 2))) =
      ∏ i ∈ Finset.Icc 1 T1.card, (c * (a + gapMass (H.take (t - 1)) T1 i) /
        (ckptStep (H.take (t - 1)) T1 i - 2)) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hi.1
    have hcard : i ≤ T1.card := hi.2
    rw [gapMass_glue_left H T1 T2 t h1 hT2 hi1 hcard hposT,
      gapMass_take_of_le H T1 t hi1 hcard h1 hposT]
    congr 2
    unfold ckptStep
    rw [tIdx_glue_left H T1 T2 t h1 hT2 hi1 hcard, tIdx_take H T1 t hi1 hcard]
    have hmem : tIdx H T1 i ∈ T1 := by
      rw [tIdx_of_le H T1 hi1 hcard]
      have hlt : i - 1 < (sort T1 (· ≤ ·)).length := by rw [Finset.length_sort]; omega
      rw [List.getD_eq_getElem _ _ hlt]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hpos_i : 1 ≤ tIdx H T1 i := hposT _ hmem
    have hlt_t : tIdx H T1 i < t := h1 _ hmem
    rw [hAt_take hlt_t hpos_i]
  have hmid : (c * (a + gapMass H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1)) /
      (ckptStep H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1) - 2)) =
      c * (a + gapMass (H.take (t - 1)) T1 (T1.card + 1)) / (hAt H t - 2) := by
    rw [gapMass_glue_mid_take H T1 T2 t h1 hT2 (by omega : t ≤ H.length + 1) ht1,
      ckptStep_glue_mid H T1 T2 t h1 hT2]
  have hright : (∏ j ∈ Finset.Icc 1 T2.card, (c * (a + gapMass H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + j)) /
        (ckptStep H (T1 ∪ insert t (T2.image (· + t))) (T1.card + 1 + j) - 2))) =
      ∏ j ∈ Finset.Icc 1 T2.card, (c * (a + gapMass (H.drop t) T2 j) /
        (ckptStep (H.drop t) T2 j - 2)) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [gapMass_glue_right H T1 T2 t h1 hT2 htH hj.1 hj.2,
      ckptStep_glue_right H T1 T2 t h1 hT2 htH hj.1 hj.2]
  rw [hleft, hmid, hright]
  have hne : hAt H t - 2 ≠ 0 := by linarith
  field_simp

theorem mem_admissibleSets {H : List ℝ} {T : Finset ℕ} :
    T ∈ admissibleSets H ↔ T ⊆ Finset.Icc 1 H.length ∧ IsAdmissible H T := by
  unfold admissibleSets
  simp [Finset.mem_powerset]

theorem isAdmissible_glue (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length)
    (hht : 2 < hAt H t) (ht1 : 1 ≤ t)
    (hA1 : IsAdmissible (H.take (t - 1)) T1) (hA2 : IsAdmissible (H.drop t) T2)
    (hsub1 : ∀ s ∈ T1, s ≤ (H.take (t - 1)).length) :
    IsAdmissible H (T1 ∪ insert t (T2.image (· + t))) := by
  intro s hs
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hs
  rcases hs with hs | hs | ⟨u, hu, rfl⟩
  · have h := hA1 s hs
    refine ⟨h.1, ?_, ?_⟩
    · have hle : s ≤ (H.take (t - 1)).length := hsub1 s hs
      rw [List.length_take] at hle
      omega
    · have hs_lt : s < t := h1 s hs
      rw [hAt_take hs_lt h.1] at *
      exact h.2.2
  · subst hs
    exact ⟨ht1, htH, hht⟩
  · have h := hA2 u hu
    have hpun : (H.drop t).length = H.length - t := List.length_drop
    refine ⟨by omega, by omega, ?_⟩
    have heq := hAt_drop H t u h.1
    have hcomm : u + t = t + u := by omega
    rw [hcomm, ← heq]
    exact h.2.2

theorem admissible_split (H : List ℝ) (T : Finset ℕ) (t : ℕ)
    (hT : IsAdmissible H T) (ht : t ∈ T) :
    ∃ T1 T2 : Finset ℕ,
      T1 = T.filter (· < t) ∧ T2 = (T.filter (t < ·)).image (· - t) ∧
      (∀ s ∈ T1, s < t) ∧ (∀ s ∈ T2, 0 < s) ∧
      T = T1 ∪ insert t (T2.image (· + t)) ∧
      IsAdmissible (H.take (t - 1)) T1 ∧ IsAdmissible (H.drop t) T2 := by
  refine ⟨T.filter (· < t), (T.filter (t < ·)).image (· - t), rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; simp at hs; exact hs.2
  · intro s hs; simp only [Finset.mem_image, Finset.mem_filter] at hs; obtain ⟨u, hu, rfl⟩ := hs; omega
  · ext s
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hs
      by_cases hst : s < t
      · exact Or.inl ⟨hs, hst⟩
      · by_cases hseq : s = t
        · subst hseq; exact Or.inr (Or.inl rfl)
        · right; right
          exact ⟨s - t, ⟨s, ⟨hs, by omega⟩, rfl⟩, by omega⟩
    · rintro (⟨hs, _⟩ | hs | ⟨u, hu, hus⟩)
      · exact hs
      · subst hs; exact ht
      · obtain ⟨x, hx, hxu⟩ := hu
        have h2 : s = x := by omega
        rw [h2]
        exact hx.1
  · intro s hs
    simp at hs
    have h := hT s hs.1
    refine ⟨h.1, ?_, ?_⟩
    · rw [List.length_take]
      omega
    · rw [hAt_take hs.2 h.1]; exact h.2.2
  · intro s hs
    simp only [Finset.mem_image, Finset.mem_filter] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    have h := hT u hu.1
    refine ⟨by omega, ?_, ?_⟩
    · rw [List.length_drop]; omega
    · have heq := hAt_drop H t (u - t) (by omega)
      have hcomm : t + (u - t) = u := by omega
      rw [hcomm] at heq
      rw [heq]
      exact h.2.2

theorem ckptCost_empty (a c Λ : ℝ) (H : List ℝ) :
    ckptCost a c Λ H ∅ = c * (Λ + H.sum) := by
  unfold ckptCost
  simp [Finset.card_empty, gapMass_empty_one]

theorem V_le_empty (a c Λ : ℝ) (H : List ℝ) :
    V a c Λ H ≤ c * (Λ + H.sum) := by
  unfold V
  have hmem : (∅ : Finset ℕ) ∈ admissibleSets H := by
    rw [mem_admissibleSets]
    exact ⟨by simp, by simp [IsAdmissible]⟩
  have h := Finset.inf'_le (ckptCost a c Λ H) hmem
  rw [ckptCost_empty] at h
  exact h

theorem admissibleSets_nonempty (H : List ℝ) : (admissibleSets H).Nonempty := by
  refine ⟨∅, ?_⟩
  rw [mem_admissibleSets]
  exact ⟨by simp, by simp [IsAdmissible]⟩

theorem V_exists_opt (a c Λ : ℝ) (H : List ℝ) :
    ∃ T ∈ admissibleSets H, V a c Λ H = ckptCost a c Λ H T := by
  unfold V
  exact Finset.exists_mem_eq_inf' (admissibleSets_nonempty H) _

theorem V_le_of_mem (a c Λ : ℝ) (H : List ℝ) {T : Finset ℕ} (hT : T ∈ admissibleSets H) :
    V a c Λ H ≤ ckptCost a c Λ H T := by
  unfold V
  exact Finset.inf'_le _ hT

theorem mem_admissibleSets_of_glue (H : List ℝ) (T1 T2 : Finset ℕ) (t : ℕ)
    (h1 : ∀ s ∈ T1, s < t) (hT2 : ∀ s ∈ T2, 0 < s) (htH : t ≤ H.length) (ht1 : 1 ≤ t)
    (hht : 2 < hAt H t)
    (hA1 : T1 ∈ admissibleSets (H.take (t - 1))) (hA2 : T2 ∈ admissibleSets (H.drop t)) :
    (T1 ∪ insert t (T2.image (· + t))) ∈ admissibleSets H := by
  rw [mem_admissibleSets] at hA1 hA2 ⊢
  obtain ⟨hsub1, hadm1⟩ := hA1
  obtain ⟨hsub2, hadm2⟩ := hA2
  refine ⟨?_, isAdmissible_glue H T1 T2 t h1 hT2 htH hht ht1 hadm1 hadm2 (by
    intro s hs
    have hh := hsub1 hs
    simp only [Finset.mem_Icc] at hh
    exact hh.2)⟩
  intro s hs
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hs
  simp only [Finset.mem_Icc]
  rcases hs with hs | hs | ⟨u, hu, rfl⟩
  · have h1s := h1 s hs
    have hsub := hsub1 hs
    simp at hsub
    omega
  · subst hs; omega
  · have hsub := hsub2 hu
    simp at hsub
    have hlen : (H.drop t).length = H.length - t := List.length_drop
    omega

theorem V_le_split (a c Λ : ℝ) (H : List ℝ) (hΛ : a ≤ Λ) {t : ℕ}
    (htH : t ≤ H.length) (ht1 : 1 ≤ t) (hht : 2 < hAt H t) :
    V a c Λ H ≤ V a c a (H.take (t - 1)) * V a c Λ (H.drop t) / (hAt H t - 2) := by
  obtain ⟨T1, hT1mem, hT1opt⟩ := V_exists_opt a c a (H.take (t - 1))
  obtain ⟨T2, hT2mem, hT2opt⟩ := V_exists_opt a c Λ (H.drop t)
  rw [mem_admissibleSets] at hT1mem hT2mem
  have h1 : ∀ s ∈ T1, s < t := by
    intro s hs
    have := hT1mem.1 hs
    simp only [Finset.mem_Icc, List.length_take] at this
    omega
  have hT2pos : ∀ s ∈ T2, 0 < s := by
    intro s hs
    have := hT2mem.1 hs
    simp at this
    exact this.1
  have hglue := mem_admissibleSets_of_glue H T1 T2 t h1 hT2pos htH ht1 hht
    (by rwa [mem_admissibleSets]) (by rwa [mem_admissibleSets])
  have hle := V_le_of_mem a c Λ H hglue
  have hT1pos : ∀ s ∈ T1, 0 < s := by
    intro s hs
    have := hT1mem.1 hs
    simp at this
    exact this.1
  have hfactor := cost_factor a c Λ H T1 T2 t h1 hT2pos htH ht1 hT1pos hht
  rw [hfactor, ← hT1opt, ← hT2opt] at hle
  exact hle

theorem cost_split_of_opt (a c Λ : ℝ) (H : List ℝ) {T : Finset ℕ} (hTmem : T ∈ admissibleSets H) :
    (T = ∅ ∧ ckptCost a c Λ H T = c * (Λ + H.sum)) ∨
    ∃ t : ℕ, ∃ T1 T2 : Finset ℕ,
      T = T1 ∪ insert t (T2.image (· + t)) ∧ t ∈ T ∧ (∀ s ∈ T1, s < t) ∧ (∀ s ∈ T2, 0 < s) ∧
      (∀ s ∈ T1, 0 < s) ∧ t ≤ H.length ∧ 1 ≤ t ∧ 2 < hAt H t ∧
      ckptCost a c Λ H T = ckptCost a c a (H.take (t - 1)) T1 * ckptCost a c Λ (H.drop t) T2 / (hAt H t - 2) ∧
      T1 ∈ admissibleSets (H.take (t - 1)) ∧ T2 ∈ admissibleSets (H.drop t) := by
  rw [mem_admissibleSets] at hTmem
  obtain ⟨hsub, hadm⟩ := hTmem
  by_cases hTem : T = ∅
  · left
    refine ⟨hTem, by rw [hTem]; exact ckptCost_empty a c Λ H⟩
  · right
    obtain ⟨t, ht⟩ := Finset.nonempty_of_ne_empty hTem
    -- use minimum element
    obtain ⟨t, htT, htmin⟩ : ∃ t ∈ T, ∀ s ∈ T, t ≤ s := by
      exact ⟨T.min' (Finset.nonempty_of_ne_empty hTem), Finset.min'_mem _ _, fun s hs => Finset.min'_le _ _ hs⟩
    obtain ⟨T1, T2, hT1, hT2, h1lt, h2pos, hTeq, hadm1, hadm2⟩ := admissible_split H T t hadm htT
    have ht_adm := hadm t htT
    have hsub_t := hsub htT
    simp only [Finset.mem_Icc] at hsub_t
    have hT1pos : ∀ s ∈ T1, 0 < s := by
      intro s hs
      rw [hT1] at hs
      simp only [Finset.mem_filter] at hs
      have hssub := hsub hs.1
      simp only [Finset.mem_Icc] at hssub
      exact hssub.1
    have hT1mem : T1 ∈ admissibleSets (H.take (t - 1)) := by
      rw [mem_admissibleSets]
      refine ⟨?_, hadm1⟩
      intro s hs
      rw [hT1] at hs
      simp only [Finset.mem_filter] at hs
      have hssub := hsub hs.1
      simp only [Finset.mem_Icc] at hssub ⊢
      rw [List.length_take]
      omega
    have hT2mem : T2 ∈ admissibleSets (H.drop t) := by
      rw [mem_admissibleSets]
      refine ⟨?_, hadm2⟩
      intro s hs
      rw [hT2] at hs
      simp only [Finset.mem_image, Finset.mem_filter] at hs
      obtain ⟨u, hu, rfl⟩ := hs
      have husub := hsub hu.1
      simp only [Finset.mem_Icc] at husub ⊢
      rw [List.length_drop]
      omega
    refine ⟨t, T1, T2, hTeq, htT, h1lt, h2pos, hT1pos, hsub_t.2, ht_adm.1, ht_adm.2.2, ?_, hT1mem, hT2mem⟩
    rw [hTeq]
    exact cost_factor a c Λ H T1 T2 t h1lt h2pos hsub_t.2 ht_adm.1 hT1pos ht_adm.2.2

theorem hAt_nonneg_of_mem (H : List ℝ) (hH : ∀ h ∈ H, 0 ≤ h) (s : ℕ) : 0 ≤ hAt H s := by
  unfold hAt
  by_cases hs : s - 1 < H.length
  · rw [List.getD_eq_getElem _ _ hs]
    exact hH _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hs)]

theorem gapMass_nonneg (H : List ℝ) (hH : ∀ h ∈ H, 0 ≤ h) (T : Finset ℕ) (i : ℕ) :
    0 ≤ gapMass H T i := by
  unfold gapMass
  apply Finset.sum_nonneg
  intro s _
  exact hAt_nonneg_of_mem H hH s

theorem ckptStep_pos_of_admissible (H : List ℝ) (T : Finset ℕ) (hT : IsAdmissible H T)
    {i : ℕ} (hi : 1 ≤ i) (hcard : i ≤ T.card) : 2 < ckptStep H T i := by
  unfold ckptStep
  have hmem : tIdx H T i ∈ T := by
    rw [tIdx_of_le H T hi hcard]
    have hlt : i - 1 < (sort T (· ≤ ·)).length := by rw [Finset.length_sort]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  exact (hT _ hmem).2.2

theorem ckptCost_nonneg (a c Λ : ℝ) (hc : 0 < c) (ha0 : 0 ≤ a) (hΛ0 : 0 ≤ Λ)
    (H : List ℝ) (hH : ∀ h ∈ H, 0 ≤ h) (T : Finset ℕ) (hT : IsAdmissible H T) :
    0 ≤ ckptCost a c Λ H T := by
  unfold ckptCost
  apply mul_nonneg
  · apply mul_nonneg (le_of_lt hc)
    have := gapMass_nonneg H hH T (T.card + 1)
    linarith
  · apply Finset.prod_nonneg
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hstep : 2 < ckptStep H T i := ckptStep_pos_of_admissible H T hT hi.1 hi.2
    have hgap := gapMass_nonneg H hH T i
    apply div_nonneg _ (by linarith)
    apply mul_nonneg (le_of_lt hc)
    linarith

theorem V_nonneg (a c Λ : ℝ) (hc : 0 < c) (ha0 : 0 ≤ a) (hΛ0 : 0 ≤ Λ)
    (H : List ℝ) (hH : ∀ h ∈ H, 0 ≤ h) : 0 ≤ V a c Λ H := by
  obtain ⟨T, hTmem, hTopt⟩ := V_exists_opt a c Λ H
  rw [hTopt]
  rw [mem_admissibleSets] at hTmem
  exact ckptCost_nonneg a c Λ hc ha0 hΛ0 H hH T hTmem.2

theorem lemma_3_3_work (a c Λ : ℝ) (hc : 0 < c) (ha : 2 ≤ a) (hΛ : a ≤ Λ) (H : List ℝ)
    (hH : ∀ h ∈ H, 0 ≤ h) (hn : 1 ≤ H.length) :
    ((V a c Λ H : ℝ) : WithTop ℝ) =
      min ((c * (Λ + H.sum) : ℝ) : WithTop ℝ)
        (((Finset.Icc 1 H.length).filter (fun t => 2 < hAt H t)).inf
          (fun t => ((V a c a (H.take (t - 1)) * V a c Λ (H.drop t) / (hAt H t - 2) : ℝ) :
            WithTop ℝ))) := by
  apply le_antisymm
  · apply le_min
    · exact WithTop.coe_le_coe.mpr (V_le_empty a c Λ H)
    · by_cases hempty : ((Finset.Icc 1 H.length).filter (fun t => 2 < hAt H t)) = ∅
      · rw [hempty]
        simp
      · have hne : ((Finset.Icc 1 H.length).filter (fun t => 2 < hAt H t)).Nonempty :=
          Finset.nonempty_of_ne_empty hempty
        rw [← Finset.inf'_eq_inf hne]
        apply Finset.le_inf'
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht
        exact WithTop.coe_le_coe.mpr (V_le_split a c Λ H hΛ ht.1.2 ht.1.1 ht.2)
  · obtain ⟨T, hTmem, hTopt⟩ := V_exists_opt a c Λ H
    rcases cost_split_of_opt a c Λ H hTmem with ⟨hTem, hcost⟩ | hsplit
    · -- V = c*(Λ+sum) ≥ min
      have hV : V a c Λ H = c * (Λ + H.sum) := by rw [hTopt, hcost]
      rw [hV]
      exact min_le_left _ _
    · obtain ⟨t, T1, T2, hTeq, htT, h1lt, h2pos, hT1pos, htHlen, ht1, hht, hfactor_eq, hT1mem, hT2mem⟩ := hsplit
      have hV : V a c Λ H = ckptCost a c a (H.take (t - 1)) T1 * ckptCost a c Λ (H.drop t) T2 / (hAt H t - 2) := by
        rw [hTopt, hfactor_eq]
      have hmem_filt : t ∈ (Finset.Icc 1 H.length).filter (fun t => 2 < hAt H t) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨ht1, htHlen⟩, hht⟩
      have hge_take : ckptCost a c a (H.take (t - 1)) T1 ≥ V a c a (H.take (t - 1)) :=
        V_le_of_mem a c a _ hT1mem
      have hge_drop : ckptCost a c Λ (H.drop t) T2 ≥ V a c Λ (H.drop t) :=
        V_le_of_mem a c Λ _ hT2mem
      have hpos_den : (0 : ℝ) < hAt H t - 2 := by linarith
      -- positivity of V's: V ≥ ? need ckptCost ≥ 0 for take/drop to conclude product ≥ product of V's.
      have hHtake : ∀ h ∈ H.take (t - 1), 0 ≤ h := fun h hh => hH h (List.mem_of_mem_take hh)
      have hHdrop : ∀ h ∈ H.drop t, 0 ≤ h := fun h hh => hH h (List.mem_of_mem_drop hh)
      have hT1adm : IsAdmissible (H.take (t - 1)) T1 := (mem_admissibleSets.mp hT1mem).2
      have hT2adm : IsAdmissible (H.drop t) T2 := (mem_admissibleSets.mp hT2mem).2
      have hcost_take_nonneg : 0 ≤ ckptCost a c a (H.take (t - 1)) T1 :=
        ckptCost_nonneg a c a hc (by linarith) (by linarith) _ hHtake T1 hT1adm
      have hVdrop_nonneg : 0 ≤ V a c Λ (H.drop t) :=
        V_nonneg a c Λ hc (by linarith) (by linarith) _ hHdrop
      have hprod : V a c a (H.take (t - 1)) * V a c Λ (H.drop t) ≤
          ckptCost a c a (H.take (t - 1)) T1 * ckptCost a c Λ (H.drop t) T2 := by
        exact mul_le_mul hge_take hge_drop hVdrop_nonneg hcost_take_nonneg
      have hdiv : V a c a (H.take (t - 1)) * V a c Λ (H.drop t) / (hAt H t - 2) ≤ V a c Λ H := by
        rw [hV]
        exact div_le_div_of_nonneg_right hprod (le_of_lt hpos_den) |>.trans_eq rfl
      -- RHS min ≤ that term ≤ V
      have hterm : (((Finset.Icc 1 H.length).filter (fun t => 2 < hAt H t)).inf
          (fun t => ((V a c a (H.take (t - 1)) * V a c Λ (H.drop t) / (hAt H t - 2) : ℝ) : WithTop ℝ)))
          ≤ ((V a c a (H.take (t - 1)) * V a c Λ (H.drop t) / (hAt H t - 2) : ℝ) : WithTop ℝ) := by
        exact Finset.inf_le hmem_filt
      exact le_trans (min_le_right _ _) (le_trans hterm (WithTop.coe_le_coe.mpr hdiv))

end Lane170Silver
















theorem solution (a c Λ : ℝ) (hc : 0 < c) (ha : 2 ≤ a) (hΛ : a ≤ Λ) (H : List ℝ)
    (hH : ∀ h ∈ H, 0 ≤ h) (hn : 1 ≤ H.length) :
    ((SilverRateLB.V a c Λ H : ℝ) : WithTop ℝ) =
      min ((c * (Λ + H.sum) : ℝ) : WithTop ℝ)
        (((Finset.Icc 1 H.length).filter (fun t => 2 < SilverRateLB.hAt H t)).inf
          (fun t => ((SilverRateLB.V a c a (H.take (t - 1)) * SilverRateLB.V a c Λ (H.drop t) / (SilverRateLB.hAt H t - 2) : ℝ) :
            WithTop ℝ))) :=
  Lane170Silver.lemma_3_3_work a c Λ hc ha hΛ H hH hn
