-- Prove2me | solution 1 for BeyondConvexity.APTAS.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:57:18.084247+00:00
-- url     : https://prove2.me/submissions/82293fae-b80d-4dfd-bc5f-371827813e0b

import Definitions.hex_42.hex_80.Def_BeyondConvexity_APTAS_nfdh

open BeyondConvexity.APTAS

namespace NfdhAux

abbrev Ent := ℕ × (ℕ × Point)

def Sep (sd : ℕ → ℝ) (e e' : Ent) : Prop :=
  e.2.1 = e'.2.1 →
    (e.2.2.1 + sd e.1 ≤ e'.2.2.1 ∨ e'.2.2.1 + sd e'.1 ≤ e.2.2.1 ∨
     e.2.2.2 + sd e.1 ≤ e'.2.2.2 ∨ e'.2.2.2 + sd e'.1 ≤ e.2.2.2)

theorem translate_square (x y a : ℝ) :
    BeyondConvexity.APTAS.translate (x, y) (square a) = Set.Icc x (x + a) ×ˢ Set.Icc y (y + a) := by
  ext ⟨u, v⟩
  simp only [BeyondConvexity.APTAS.translate, square, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists,
    Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨p, q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨u - x, v - y, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by ring, by ring⟩

theorem sub_square (x y a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x + a ≤ 1) (hy1 : y + a ≤ 1) :
    BeyondConvexity.APTAS.translate (x, y) (square a) ⊆ square 1 := by
  rw [translate_square]
  intro ⟨u, v⟩ h
  simp only [Set.mem_prod, Set.mem_Icc] at h
  simp only [square, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

theorem disj_square (x y a x' y' a' : ℝ)
    (h : x + a ≤ x' ∨ x' + a' ≤ x ∨ y + a ≤ y' ∨ y' + a' ≤ y) :
    Disjoint (interior (BeyondConvexity.APTAS.translate (x, y) (square a))) (interior (BeyondConvexity.APTAS.translate (x', y') (square a'))) := by
  rw [translate_square, translate_square, interior_prod_eq, interior_prod_eq]
  simp only [interior_Icc]
  rw [Set.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  simp only [Set.mem_prod, Set.mem_Ioo] at h1 h2
  rcases h with h | h | h | h <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1.1, h2.1.2, h2.2.1, h2.2.2]

end NfdhAux

namespace NfdhAux

def Inv (sd : ℕ → ℝ) (η : ℝ) (s : ShelfState) (D last : ℝ) : Prop :=
  1 ≤ s.bins ∧
  (∀ e ∈ s.placed, e.2.1 < s.bins ∧ 0 ≤ e.2.2.1 ∧ 0 ≤ e.2.2.2 ∧ e.2.2.1 + sd e.1 ≤ 1 ∧
      e.2.2.2 + sd e.1 ≤ 1 ∧ 0 ≤ sd e.1) ∧
  s.placed.Pairwise (Sep sd) ∧
  (∀ e ∈ s.placed, e.2.1 = s.bins - 1 →
      e.2.2.2 + sd e.1 ≤ s.y ∨ (e.2.2.2 = s.y ∧ e.2.2.1 + sd e.1 ≤ s.x ∧ sd e.1 ≤ s.height)) ∧
  0 ≤ s.x ∧ 0 ≤ s.y ∧ s.y + s.height ≤ 1 ∧ 0 ≤ last ∧ last ≤ s.height ∧
  ∃ Dfin Abin Ashelf h1 : ℝ, D = Dfin + Abin ∧ (1 - η) * ((s.bins : ℝ) - 1) ≤ 2 * Dfin ∧
     Ashelf + (1 - η) * (s.y + s.height - h1) ≤ Abin ∧ h1 ^ 2 ≤ Abin ∧ last * s.x ≤ Ashelf ∧
     s.height ≤ h1 ∧ h1 ≤ η

theorem step (sd : ℕ → ℝ) (η : ℝ) (s : ShelfState) (D last : ℝ) (i : ℕ)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hInv : Inv sd η s D last)
    (ha0 : 0 < sd i) (hal : sd i ≤ last) (haη : sd i ≤ η) :
    Inv sd η (shelfStep s (i, sd i)) (D + sd i ^ 2) (sd i) := by
  obtain ⟨hb, hG1, hG2, hG3, hx, hy, hyh, hl0, hlh, Dfin, Abin, Ashelf, h1, hD, hDf, hA, hh1, hAs,
    hhh, hhη⟩ := hInv
  generalize hai : sd i = a at *
  have hbne : s.bins ≠ 0 := (by first | (dsimp only; omega) | omega)
  unfold shelfStep
  simp only [hbne, if_false]
  have hah : a ≤ s.height := le_trans hal hlh
  split_ifs with h2 h3
  · -- same shelf
    refine ⟨hb, ?_, ?_, ?_, ?_, hy, hyh, ha0.le, hah, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hG1 e he
      · rw [List.mem_singleton] at he
        subst he
        dsimp only
        refine ⟨(by first | (dsimp only; omega) | omega), hx, hy, by rw [hai]; linarith, by rw [hai]; linarith, by rw [hai]; exact ha0.le⟩
    · refine List.pairwise_append.2 ⟨hG2, List.pairwise_singleton _ _, ?_⟩
      intro e he e' he' hbin
      rw [List.mem_singleton] at he'
      subst he'
      dsimp only at hbin ⊢
      rw [hai]
      rcases hG3 e he hbin with h | ⟨h, h', _⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h'
    · intro e he hbin
      rcases List.mem_append.1 he with he | he
      · rcases hG3 e he hbin with h | ⟨h, h', h''⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, by linarith, h''⟩
      · rw [List.mem_singleton] at he
        subst he
        dsimp only
        exact Or.inr ⟨rfl, by rw [hai], by rw [hai]; exact hah⟩
    · linarith
    · refine ⟨Dfin, Abin + a ^ 2, Ashelf + a ^ 2, h1, by linarith, hDf, by linarith, by nlinarith [sq_nonneg a], ?_, hhh, hhη⟩
      nlinarith [mul_le_mul_of_nonneg_right hal hx]
  · -- new shelf
    refine ⟨hb, ?_, ?_, ?_, ha0.le, by show (0:ℝ) ≤ s.y + s.height; linarith, by show s.y + s.height + a ≤ 1; linarith, ha0.le, le_rfl, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hG1 e he
      · rw [List.mem_singleton] at he
        subst he
        dsimp only
        refine ⟨(by first | (dsimp only; omega) | omega), le_rfl, by linarith, by rw [hai]; linarith, by rw [hai]; linarith, by rw [hai]; exact ha0.le⟩
    · refine List.pairwise_append.2 ⟨hG2, List.pairwise_singleton _ _, ?_⟩
      intro e he e' he' hbin
      rw [List.mem_singleton] at he'
      subst he'
      dsimp only at hbin ⊢
      rw [hai]
      refine Or.inr (Or.inr (Or.inl ?_))
      rcases hG3 e he hbin with h | ⟨h, h', h''⟩
      · linarith
      · linarith
    · intro e he hbin
      rcases List.mem_append.1 he with he | he
      · refine Or.inl ?_
        rcases hG3 e he hbin with h | ⟨h, h', h''⟩
        · linarith
        · linarith
      · rw [List.mem_singleton] at he
        subst he
        dsimp only
        exact Or.inr ⟨rfl, by rw [hai]; linarith, by rw [hai]⟩
    · refine ⟨Dfin, Abin + a ^ 2, a ^ 2, h1, by linarith, hDf, ?_, by nlinarith [sq_nonneg a], by nlinarith, by linarith, hhη⟩
      have h4 : (1 - η) * a ≤ Ashelf := by
        nlinarith [mul_le_mul_of_nonneg_right hal hx, mul_nonneg ha0.le (sub_nonneg.2 haη),
          mul_nonneg ha0.le (show 0 ≤ s.x + a - 1 by linarith)]
      nlinarith
  · -- new bin
    have hbd : ∀ e ∈ s.placed, e.2.1 < s.bins := fun e he => (hG1 e he).1
    have ha1 : a ≤ 1 := by linarith
    have key : (1 - η) ≤ 2 * Abin := by
      have h4 : (1 - η) * a ≤ Ashelf := by
        nlinarith [mul_le_mul_of_nonneg_right hal hx, mul_nonneg ha0.le (sub_nonneg.2 haη),
          mul_nonneg ha0.le (show 0 ≤ s.x + a - 1 by linarith)]
      have h5 : (1 - η) * (1 - h1) ≤ Abin := by
        nlinarith [mul_nonneg (show 0 ≤ 1 - η by linarith) (show 0 ≤ s.y + s.height + a - 1 by linarith)]
      by_cases hc : h1 ≤ 1 / 2
      · nlinarith
      · push Not at hc
        nlinarith
    refine ⟨(by first | (dsimp only; omega) | omega), ?_, ?_, ?_, ha0.le, le_rfl, by show (0:ℝ) + a ≤ 1; linarith, ha0.le, le_rfl, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hG1 e he
        exact ⟨(by first | (dsimp only; omega) | omega), h2', h3', h4', h5', h6'⟩
      · rw [List.mem_singleton] at he
        subst he
        dsimp only
        refine ⟨(by first | (dsimp only; omega) | omega), le_rfl, le_rfl, by rw [hai]; linarith, by rw [hai]; linarith, by rw [hai]; exact ha0.le⟩
    · refine List.pairwise_append.2 ⟨hG2, List.pairwise_singleton _ _, ?_⟩
      intro e he e' he' hbin
      rw [List.mem_singleton] at he'
      subst he'
      dsimp only at hbin
      have := hbd e he
      omega
    · intro e he hbin
      rcases List.mem_append.1 he with he | he
      · have := hbd e he
        dsimp only at hbin
        omega
      · rw [List.mem_singleton] at he
        subst he
        dsimp only
        exact Or.inr ⟨rfl, by rw [hai]; linarith, by rw [hai]⟩
    · refine ⟨Dfin + Abin, a ^ 2, a ^ 2, a, by linarith, ?_, by nlinarith, le_rfl, by nlinarith, le_rfl, haη⟩
      push_cast
      nlinarith

end NfdhAux

namespace NfdhAux

theorem fold_inv (sd : ℕ → ℝ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∀ (l : List (ℕ × ℝ)) (s : ShelfState) (D last : ℝ), Inv sd η s D last →
    (∀ r ∈ l, sd r.1 = r.2 ∧ 0 < r.2 ∧ r.2 ≤ η) →
    l.Pairwise (fun a b => b.2 ≤ a.2) → (∀ r ∈ l, r.2 ≤ last) →
    ∃ D' last', Inv sd η (l.foldl shelfStep s) D' last' ∧
      D' = D + (l.map (fun r => r.2 ^ 2)).sum
  | [], s, D, last, h, _, _, _ => ⟨D, last, h, by simp⟩
  | (i, a) :: t, s, D, last, h, hr, hp, hl => by
    have h1 := hr (i, a) (by simp)
    have hst := step sd η s D last i hη0 hη1 h (by rw [h1.1]; exact h1.2.1)
      (by rw [h1.1]; exact hl _ (by simp)) (by rw [h1.1]; exact h1.2.2)
    rw [h1.1] at hst
    obtain ⟨D', last', hI, hD'⟩ := fold_inv sd η hη0 hη1 t (shelfStep s (i, a)) (D + a ^ 2) a hst
      (fun r hr' => hr r (by simp [hr'])) (List.pairwise_cons.1 hp).2
      (fun r hr' => (List.pairwise_cons.1 hp).1 r hr')
    refine ⟨D', last', by simpa [List.foldl] using hI, ?_⟩
    rw [hD']; simp; ring

theorem fold_labels (l : List (ℕ × ℝ)) : ∀ (s : ShelfState),
    ((l.foldl shelfStep s).placed.map Prod.fst) = s.placed.map Prod.fst ++ l.map Prod.fst := by
  induction l with
  | nil => intro s; simp
  | cons r t ih =>
    intro s
    rw [List.foldl_cons, ih]
    have : (shelfStep s r).placed.map Prod.fst = s.placed.map Prod.fst ++ [r.1] := by
      unfold shelfStep
      by_cases h0 : s.bins = 0
      · simp [h0]
      · by_cases h1 : s.x + r.2 ≤ 1
        · simp [h0, h1]
        · by_cases h2 : s.y + s.height + r.2 ≤ 1 <;> simp [h0, h1, h2]
    rw [this]; simp

theorem fold_bins (l : List (ℕ × ℝ)) : ∀ (s : ShelfState), s.bins ≤ (l.foldl shelfStep s).bins := by
  induction l with
  | nil => intro s; simp
  | cons r t ih =>
    intro s
    rw [List.foldl_cons]
    refine le_trans ?_ (ih _)
    unfold shelfStep
    by_cases h0 : s.bins = 0
    · simp [h0]
    · by_cases h1 : s.x + r.2 ≤ 1
      · simp [h0, h1]
      · by_cases h2 : s.y + s.height + r.2 ≤ 1 <;> simp [h0, h1, h2]

theorem sorted_pw (labeled : List (ℕ × ℝ)) :
    (labeled.mergeSort (fun a b => decide (b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))).Pairwise
      (fun a b => b.2 ≤ a.2) := by
  have := List.pairwise_mergeSort (le := fun a b : ℕ × ℝ => decide (b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at *
      rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, by omega⟩)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy a.2 b.2 with h | h | h
      · right; left; exact h
      · by_cases h' : a.1 ≤ b.1
        · left; right; exact ⟨h, h'⟩
        · right; right; exact ⟨h.symm, by omega⟩
      · left; left; exact h) labeled
  refine this.imp ?_
  intro a b h
  simp only [decide_eq_true_eq] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.ge

end NfdhAux

namespace NfdhAux

theorem foldl_max_ge (l : List ℝ) : ∀ (m : ℝ), m ≤ l.foldl max m ∧ ∀ a ∈ l, a ≤ l.foldl max m := by
  induction l with
  | nil => intro m; simp
  | cons x t ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (max m x)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a ha

instance (sd : ℕ → ℝ) : Std.Symm (Sep sd) :=
  ⟨fun a b h hb => by
    rcases h hb.symm with h | h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]⟩

theorem init_inv (sd : ℕ → ℝ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) (i : ℕ) (a : ℝ)
    (hi : sd i = a) (ha0 : 0 < a) (haη : a ≤ η) :
    Inv sd η (shelfStep emptyShelf (i, a)) (a ^ 2) a := by
  have hs0 : shelfStep emptyShelf (i, a) = ⟨1, a, 0, a, [(i, (0, (0, 0)))]⟩ := by
    simp [shelfStep, emptyShelf]
  rw [hs0]
  refine ⟨le_rfl, ?_, ?_, ?_, ha0.le, le_rfl, by show (0:ℝ) + a ≤ 1; linarith, ha0.le, le_rfl, ?_⟩
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    refine ⟨by simp, le_rfl, le_rfl, ?_, ?_, ?_⟩ <;> simp only [hi] <;> linarith
  · simp
  · intro e he _
    rw [List.mem_singleton] at he
    subst he
    exact Or.inr ⟨rfl, by simp [hi], by simp [hi]⟩
  · refine ⟨0, a ^ 2, a ^ 2, a, by simp, by simp, by simp, by simp, by simp [sq], le_rfl, haη⟩

theorem main (sides : List ℝ) (hP : ∀ a ∈ sides, 0 < a) (hS : sides.foldl max 0 < 1) :
    SquarePacking sides (nfdh sides) ∧
      ((nfdh sides).bins : ℝ) ≤
        (2 * (sides.map (fun a => a ^ 2)).sum + sides.foldl max 0) /
          (1 - sides.foldl max 0) + 1 := by
  obtain ⟨hη0, hηle⟩ := foldl_max_ge sides 0
  generalize hηdef : sides.foldl max 0 = η at *
  have hD : (1 - η) ≠ 0 := by linarith
  have hDpos : 0 < 1 - η := by linarith
  by_cases hnil : sides = []
  · subst hnil
    have : nfdh [] = ⟨0, []⟩ := by simp [nfdh, nfdhState, emptyShelf]
    rw [this]
    refine ⟨⟨by simp, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    simp only [List.foldl_nil] at hηdef
    subst hηdef
    simp
  set sd : ℕ → ℝ := fun i => sides.getD i 0 with hsd
  set labeled : List (ℕ × ℝ) := sides.zipIdx.map (fun p => (p.2, p.1)) with hlab
  set sorted := labeled.mergeSort (fun a b => decide (b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))
    with hsorted
  have hmemlab : ∀ r ∈ labeled, sd r.1 = r.2 ∧ 0 < r.2 ∧ r.2 ≤ η := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    rw [List.mem_zipIdx_iff_getElem?] at hp
    have hmem : p.1 ∈ sides := List.mem_of_getElem? hp
    refine ⟨?_, hP _ hmem, hηle _ hmem⟩
    simp [hsd, List.getD_eq_getElem?_getD, hp]
  have hperm : sorted.Perm labeled := List.mergeSort_perm _ _
  have hlabels : labeled.map Prod.fst = List.range sides.length := by
    simp [hlab, List.map_map, Function.comp_def, List.zipIdx_map_snd, List.range_eq_range']
  have hnodup : (sorted.map Prod.fst).Nodup :=
    (hperm.map _).nodup_iff.2 (hlabels ▸ List.nodup_range)
  have hsq : (sorted.map (fun r => r.2 ^ 2)).sum = (sides.map (fun a => a ^ 2)).sum := by
    rw [(hperm.map _).sum_eq]
    have hz : sides.zipIdx.map Prod.fst = sides := by simp
    have h2 : labeled.map (fun r => r.2 ^ 2) = (sides.zipIdx.map Prod.fst).map (fun a => a ^ 2) := by
      simp only [hlab, List.map_map, Function.comp_def]
    rw [h2, hz]
  have hmemS : ∀ r ∈ sorted, sd r.1 = r.2 ∧ 0 < r.2 ∧ r.2 ≤ η :=
    fun r hr => hmemlab r (hperm.subset hr)
  have hpw := sorted_pw labeled
  have hsne : sorted ≠ [] := by
    intro h
    have := hperm.length_eq
    rw [h] at this
    simp [hlab] at this
    exact hnil (List.length_eq_zero_iff.1 this.symm)
  obtain ⟨r0, t, hrt⟩ := List.exists_cons_of_ne_nil hsne
  have hnfdhS : nfdhState sides = sorted.foldl shelfStep emptyShelf := rfl
  have hr0 := hmemS r0 (by rw [hrt]; simp)
  have hpw' : (r0 :: t).Pairwise (fun a b => b.2 ≤ a.2) := hrt ▸ hpw
  have hinit := init_inv sd η hη0 hS r0.1 r0.2 hr0.1 hr0.2.1 hr0.2.2
  obtain ⟨D', last', hI, hD'⟩ := fold_inv sd η hη0 hS t _ _ _ hinit
    (fun r hr => hmemS r (by rw [hrt]; exact List.mem_cons_of_mem _ hr))
    (List.pairwise_cons.1 hpw').2 (fun r hr => (List.pairwise_cons.1 hpw').1 r hr)
  have hF : nfdhState sides = t.foldl shelfStep (shelfStep emptyShelf r0) := by
    rw [hnfdhS, hrt]; rfl
  rw [← hF] at hI
  have hsumS : (sorted.map (fun r => r.2 ^ 2)).sum = r0.2 ^ 2 + (t.map (fun r => r.2 ^ 2)).sum := by
    rw [hrt]; simp
  have hbins : (nfdh sides).bins = (nfdhState sides).bins := rfl
  obtain ⟨hb1, hG1, hG2, -, -, -, -, -, -, Dfin, Abin, Ashelf, h1, hDe, hDf, -, hh1, -, -, -⟩ := hI
  constructor
  · have hlabP : (nfdhState sides).placed.map Prod.fst = sorted.map Prod.fst := by
      rw [hnfdhS, fold_labels]; simp [emptyShelf]
    have hexists : ∀ i < sides.length, ∃ e ∈ (nfdhState sides).placed, e.1 = i ∧
        (nfdh sides).entry i = e.2 := by
      intro i hi
      have hmem : i ∈ (nfdhState sides).placed.map Prod.fst := by
        rw [hlabP]
        have : i ∈ labeled.map Prod.fst := by rw [hlabels]; exact List.mem_range.2 hi
        exact (hperm.map Prod.fst).symm.subset this
      obtain ⟨e', he', hei⟩ := List.mem_map.1 hmem
      have hsome : ((nfdhState sides).placed.find? (fun p => decide (p.1 = i))).isSome = true :=
        List.find?_isSome.2 ⟨e', he', by simp [hei]⟩
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 hsome
      refine ⟨e0, List.mem_of_find?_eq_some he0, by simpa using List.find?_some he0, ?_⟩
      simp [Packing.entry, nfdh, List.getD_eq_getElem?_getD, hi, he0]
    have hlen : (nfdh sides).placements.length = sides.length := by simp [nfdh]
    have hsg : ∀ i : Fin sides.length, sides.get i = sd i.1 := by
      intro i; simp [hsd, List.getD_eq_getElem?_getD]
    refine ⟨hlen, ?_, ?_⟩
    · intro i
      obtain ⟨e, he, hei, hent⟩ := hexists i i.2
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hG1 e he
      rw [hent, hbins, hsg]
      refine ⟨b1, ?_⟩
      rw [← hei]
      exact sub_square _ _ _ b2 b3 b4 b5
    · intro i j hij hbin
      obtain ⟨e, he, hei, hent⟩ := hexists i i.2
      obtain ⟨f, hf, hfj, hentf⟩ := hexists j j.2
      have hne : e ≠ f := by
        intro h; apply hij; apply Fin.ext; rw [← hei, ← hfj, h]
      have hsep := hG2.forall he hf hne
      rw [hent, hentf] at hbin ⊢
      rw [hsg, hsg, ← hei, ← hfj]
      exact disj_square _ _ _ _ _ _ (hsep hbin)
  · rw [hbins]
    have hDsum : Dfin + Abin = (sides.map (fun a => a ^ 2)).sum := by
      rw [← hDe, hD', ← hsumS, hsq]
    have hA : (1 - η) * (((nfdhState sides).bins : ℝ) - 1) ≤ 2 * (sides.map (fun a => a ^ 2)).sum := by
      nlinarith [sq_nonneg h1]
    have h3 : (((nfdhState sides).bins : ℝ) - 1) ≤ 2 * (sides.map (fun a => a ^ 2)).sum / (1 - η) := by
      rw [le_div_iff₀ hDpos]; linarith
    have h4 : 2 * (sides.map (fun a => a ^ 2)).sum / (1 - η) ≤
        (2 * (sides.map (fun a => a ^ 2)).sum + η) / (1 - η) :=
      div_le_div_of_nonneg_right (by linarith) hDpos.le
    linarith

end NfdhAux

theorem solution (sides : List ℝ)
    (hPositive : ∀ a ∈ sides, 0 < a)
    (hSmall : sides.foldl max 0 < 1) :
    SquarePacking sides (nfdh sides) ∧
      ((nfdh sides).bins : ℝ) ≤
        (2 * (sides.map (fun a => a ^ 2)).sum + sides.foldl max 0) /
          (1 - sides.foldl max 0) + 1 :=
  NfdhAux.main sides hPositive hSmall
