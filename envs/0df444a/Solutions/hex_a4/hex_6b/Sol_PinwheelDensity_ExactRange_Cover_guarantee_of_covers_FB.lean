-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.guarantee_of_covers_FB
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:56.769373+00:00
-- url     : https://prove2.me/submissions/c67caa0b-058a-4f33-973c-6d4288c0b288

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c8.hex_0f.Def_PinwheelDensity_ExactRange_cellOf
import Definitions.hex_44.hex_57.Def_PinwheelDensity_ExactRange_checkRun
import Theorems.hex_9e.hex_f2.Thm_PinwheelDensity_ExactRange_Cover_guarantee_of_covers

-- ===== Solutions/Lib/C3Copy.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Dev.FoldAux

open PinwheelDensity.ExactRange

/-! ### Counting executions -/

theorem cnt_succ (s : ℕ → Option ℕ) (i t w : ℕ) :
    cnt s i t (w + 1) = cnt s i t w + if s (t + w) = some i then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append]
  by_cases h : s (t + w) = some i <;> simp [h]

theorem cnt_add (s : ℕ → Option ℕ) (i t a b : ℕ) :
    cnt s i t (a + b) = cnt s i t a + cnt s i (t + a) b := by
  induction b with
  | zero => simp [cnt]
  | succ b ih =>
    rw [← add_assoc, cnt_succ, cnt_succ, ih, add_assoc, add_assoc]

theorem cnt_mono_of_imp (s s' : ℕ → Option ℕ) (i i' t w : ℕ)
    (h : ∀ k, k < w → s (t + k) = some i → s' (t + k) = some i') :
    cnt s i t w ≤ cnt s' i' t w := by
  induction w with
  | zero => simp [cnt]
  | succ w ih =>
    rw [cnt_succ, cnt_succ]
    have := ih (fun k hk => h k (by omega))
    by_cases h1 : s (t + w) = some i
    · have h2 := h w (by omega) h1
      simp [h1, h2]; omega
    · simp only [h1, if_false]
      split_ifs <;> omega

theorem cnt_congr (s s' : ℕ → Option ℕ) (i t w : ℕ)
    (h : ∀ k, k < w → (s (t + k) = some i ↔ s' (t + k) = some i)) :
    cnt s i t w = cnt s' i t w :=
  le_antisymm (cnt_mono_of_imp s s' i i t w fun k hk => (h k hk).1)
    (cnt_mono_of_imp s' s i i t w fun k hk => (h k hk).2)

theorem serves_mono {s : ℕ → Option ℕ} {i : ℕ} {a a' : ℚ} (ha : 0 < a) (haa : a ≤ a')
    (h : Serves s i a) : Serves s i a' := by
  intro t w
  refine le_trans (Nat.floor_le_floor ?_) (h t w)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha haa

/-! ### Lemma A.2 / A.3: relabeling, deletion, monotonicity -/

/-- Relabeling, deletion and monotonicity at once (Lemmas A.2 and A.3): if every entry `B[j]`
of `B` is at least the entry `A[σ j]` of a schedulable list `A`, for an index map `σ` that is
injective on the positions of `B`, then `B` is schedulable. -/
theorem RatSchedulable.of_embed {A B : List ℚ} (σ : ℕ → ℕ)
    (hinj : ∀ j k, j < B.length → k < B.length → σ j = σ k → j = k)
    (hle : ∀ j (hj : j < B.length), ∃ a, A[σ j]? = some a ∧ a ≤ B[j])
    (hA : RatSchedulable A) : RatSchedulable B := by
  classical
  obtain ⟨hpos, s, hs⟩ := hA
  have hσ : ∀ j (hj : j < B.length), ∃ h : σ j < A.length, A[σ j] ≤ B[j] := by
    intro j hj
    obtain ⟨a, ha, hab⟩ := hle j hj
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    exact ⟨h, hab⟩
  have hApos : ∀ j (hj : j < B.length), 0 < A[σ j]'(hσ j hj).1 :=
    fun j hj => hpos _ (List.getElem_mem _)
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact lt_of_lt_of_le (hApos j hj) (hσ j hj).2
  · let s' : ℕ → Option ℕ := fun t =>
      match s t with
      | none => none
      | some k => if h : ∃ j, j < B.length ∧ σ j = k then some (Classical.choose h) else none
    refine ⟨s', fun j hj => ?_⟩
    have h1 : Serves s (σ j) B[j] :=
      serves_mono (hApos j hj) (hσ j hj).2 (hs (σ j) (hσ j hj).1)
    intro t w
    refine le_trans (h1 t w) (cnt_mono_of_imp s s' _ _ t w fun k _ hk => ?_)
    have hex : ∃ j', j' < B.length ∧ σ j' = σ j := ⟨j, hj, rfl⟩
    have hc := Classical.choose_spec hex
    have := hinj _ _ hc.1 hj hc.2
    simp only [s', hk, dif_pos hex]
    rw [this]

theorem perm_index {α : Type} {A B : List α} (h : A.Perm B) :
    ∃ σ : ℕ → ℕ, (∀ j, j < B.length → σ j < A.length ∧ A[σ j]? = B[j]?) ∧
      ∀ j k, j < B.length → k < B.length → σ j = σ k → j = k := by
  induction h with
  | nil => exact ⟨id, by simp, by simp⟩
  | cons x _ ih =>
    obtain ⟨σ, h1, h2⟩ := ih
    refine ⟨fun j => if j = 0 then 0 else σ (j - 1) + 1, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have := h1 j (by simpa using hj)
        simp only [List.length_cons] at hj ⊢
        simp [this.2]; omega
    · intro j k hj hk hjk
      simp only [List.length_cons] at hj hk
      cases j <;> cases k <;> simp at hjk ⊢
      exact h2 _ _ (by omega) (by omega) hjk
  | swap x y l =>
    refine ⟨fun j => if j = 0 then 1 else if j = 1 then 0 else j, ?_, ?_⟩
    · intro j hj
      simp only [List.length_cons] at hj ⊢
      rcases j with _ | _ | j <;> simp
      omega
    · intro j k hj hk hjk
      simp only at hjk
      split_ifs at hjk <;> omega
  | trans _ _ ih1 ih2 =>
    obtain ⟨σ1, a1, b1⟩ := ih1
    obtain ⟨σ2, a2, b2⟩ := ih2
    refine ⟨fun j => σ1 (σ2 j), ?_, ?_⟩
    · intro j hj
      obtain ⟨c1, c2⟩ := a2 j hj
      obtain ⟨d1, d2⟩ := a1 (σ2 j) c1
      exact ⟨d1, d2.trans c2⟩
    · intro j k hj hk h
      exact b2 j k hj hk (b1 _ _ (a2 j hj).1 (a2 k hk).1 h)

/-- Componentwise `≤` as `List.Forall₂`. -/
theorem leAll_iff : ∀ (l m : List ℚ), leAll l m = true ↔ List.Forall₂ (· ≤ ·) l m
  | [], [] => by simp [leAll]
  | [], _ :: _ => by simp [leAll]
  | _ :: _, [] => by simp [leAll]
  | a :: l, b :: m => by simp [leAll, leAll_iff l m]

/-- Lemma A.2: schedulability is invariant under permutations. -/
theorem RatSchedulable.perm {A B : List ℚ} (h : A.Perm B) (hA : RatSchedulable A) :
    RatSchedulable B := by
  obtain ⟨σ, h1, h2⟩ := perm_index h
  refine RatSchedulable.of_embed σ h2 (fun j hj => ?_) hA
  obtain ⟨c1, c2⟩ := h1 j hj
  exact ⟨B[j], by rw [c2]; simp [hj], le_refl _⟩

/-- Lemma A.3: schedulability is monotone in the periods (componentwise). -/
theorem RatSchedulable.mono {A B : List ℚ} (h : List.Forall₂ (· ≤ ·) A B)
    (hA : RatSchedulable A) : RatSchedulable B := by
  obtain ⟨hl, hge⟩ := List.forall₂_iff_get.mp h
  refine RatSchedulable.of_embed id (fun j k _ _ hjk => hjk) (fun j hj => ?_) hA
  have hj' : j < A.length := by omega
  exact ⟨A[j], by simp [hj'], by simpa using hge j hj' hj⟩

/-! ### Lemma A.4: the pair fold -/

theorem half_floor {x m : ℚ} (hm : 0 < m) (hx : 2 * m ≤ x) (w : ℕ) :
    ⌊(w : ℚ) / x⌋₊ ≤ ⌊(w : ℚ) / m⌋₊ / 2 := by
  have h2 := Nat.floor_div_natCast ((w : ℚ) / m) 2
  push_cast at h2
  rw [← h2]
  refine Nat.floor_le_floor ?_
  rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
  have : (0 : ℚ) ≤ w := Nat.cast_nonneg _
  nlinarith

/-- Lemma A.4 (pair fold): if `A ++ [min x y / 2]` is schedulable, so is `A ++ [x, y]`. -/
theorem RatSchedulable.pairFold {A : List ℚ} {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h : RatSchedulable (A ++ [min x y / 2])) : RatSchedulable (A ++ [x, y]) := by
  obtain ⟨hpos, s, hs⟩ := h
  have hμ : 0 < min x y / 2 := by have := lt_min hx hy; linarith
  let ν := A.length
  let N : ℕ → ℕ := fun t => cnt s ν 0 t
  let s' : ℕ → Option ℕ := fun t =>
    if s t = some ν then (if N t % 2 = 0 then some ν else some (ν + 1))
    else if s t = some (ν + 1) then none else s t
  have e1 : ∀ t, s' t = some ν ↔ s t = some ν ∧ N t % 2 = 0 := by
    intro t; simp only [s']; split_ifs <;> simp_all
  have e2 : ∀ t, s' t = some (ν + 1) ↔ s t = some ν ∧ ¬ N t % 2 = 0 := by
    intro t; simp only [s']; split_ifs <;> simp_all
  have e3 : ∀ t i, i < ν → (s' t = some i ↔ s t = some i) := by
    intro t i hi; simp only [s']; split_ifs <;> simp_all <;> omega
  have key : ∀ t w, cnt s' ν t w = (cnt s ν t w + (if N t % 2 = 0 then 1 else 0)) / 2 ∧
      cnt s' (ν + 1) t w = (cnt s ν t w + (if N t % 2 = 0 then 0 else 1)) / 2 := by
    intro t w
    induction w with
    | zero => split_ifs <;> simp [cnt]
    | succ w ih =>
      simp only [cnt_succ]
      have hN : N (t + w) = N t + cnt s ν t w := by
        have := cnt_add s ν 0 t w
        simpa [N] using this
      have f1 := e1 (t + w)
      have f2 := e2 (t + w)
      rw [hN] at f1 f2
      obtain ⟨ih1, ih2⟩ := ih
      by_cases hc : s (t + w) = some ν
      · by_cases hp : (N t + cnt s ν t w) % 2 = 0
        · have g1 : s' (t + w) = some ν := f1.2 ⟨hc, hp⟩
          have g2 : ¬ s' (t + w) = some (ν + 1) := fun hh => (f2.1 hh).2 hp
          simp [g1, g2, hc]
          split_ifs at ih1 ih2 ⊢ <;> omega
        · have g1 : ¬ s' (t + w) = some ν := fun hh => hp (f1.1 hh).2
          have g2 : s' (t + w) = some (ν + 1) := f2.2 ⟨hc, hp⟩
          simp [g1, g2, hc]
          split_ifs at ih1 ih2 ⊢ <;> omega
      · have g1 : ¬ s' (t + w) = some ν := fun hh => hc (f1.1 hh).1
        have g2 : ¬ s' (t + w) = some (ν + 1) := fun hh => hc (f2.1 hh).1
        simp [g1, g2, hc]
        split_ifs at ih1 ih2 ⊢ <;> omega
  refine ⟨?_, s', ?_⟩
  · intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl
    · exact hpos a (by simp [ha])
    · exact hx
    · exact hy
  · intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil, ν] at hi
    have hAl : (A ++ [x, y]).length = A.length + 2 := by simp
    rcases Nat.lt_or_ge i A.length with hlt | hge
    · have e : (A ++ [x, y])[i] = (A ++ [min x y / 2])[i]'(by simp; omega) := by
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      intro t w
      rw [e]
      have := hs i (by simp; omega) t w
      rw [cnt_congr s' s i t w (fun k _ => e3 _ i hlt)]
      exact this
    · have hμs : (A ++ [min x y / 2])[ν]'(by simp [ν]) = min x y / 2 := by simp [ν]
      have hs0 := hs ν (by simp [ν])
      rw [hμs] at hs0
      rcases (show i = A.length ∨ i = A.length + 1 by omega) with rfl | rfl
      · have e : (A ++ [x, y])[A.length] = x := by simp
        intro t w
        rw [e]
        have := half_floor (x := x) (m := min x y / 2) hμ (by have := min_le_left x y; linarith) w
        have h3 := hs0 t w
        have h4 := (key t w).1
        rw [h4]
        have : ⌊(w : ℚ) / x⌋₊ ≤ cnt s ν t w / 2 := le_trans this (Nat.div_le_div_right h3)
        omega
      · have e : (A ++ [x, y])[A.length + 1] = y := by simp
        intro t w
        rw [e]
        have := half_floor (x := y) (m := min x y / 2) hμ (by have := min_le_right x y; linarith) w
        have h3 := hs0 t w
        have h4 := (key t w).2
        rw [h4]
        have : ⌊(w : ℚ) / y⌋₊ ≤ cnt s ν t w / 2 := le_trans this (Nat.div_le_div_right h3)
        omega

/-! ### Lemma A.5: sorting is monotone -/

theorem sortQ_perm (l : List ℚ) : (sortQ l).Perm l := List.perm_insertionSort _ l

theorem sortQ_sorted (l : List ℚ) : (sortQ l).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ l

theorem sortQ_cons (a : ℚ) (l : List ℚ) :
    sortQ (a :: l) = List.orderedInsert (· ≤ ·) a (sortQ l) := by
  simp [sortQ]

/-- Sorting only depends on the multiset of entries. -/
theorem sortQ_congr_perm {l l' : List ℚ} (h : l.Perm l') : sortQ l = sortQ l' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sortQ_sorted l) (sortQ_sorted l') ((sortQ_perm l).trans (h.trans (sortQ_perm l').symm))

theorem fle_refl : ∀ l : List ℚ, List.Forall₂ (· ≤ ·) l l := fun l =>
  List.forall₂_same.2 (fun _ _ => le_rfl)

theorem fle_trans {a b c : List ℚ} (h1 : List.Forall₂ (· ≤ ·) a b)
    (h2 : List.Forall₂ (· ≤ ·) b c) : List.Forall₂ (· ≤ ·) a c := by
  induction h1 generalizing c with
  | nil => exact h2
  | cons h t ih =>
    cases h2 with
    | cons h' t' => exact List.Forall₂.cons (le_trans h h') (ih t')

theorem ins_ge {x b : ℚ} {L : List ℚ} (hL : L.Pairwise (· ≤ ·)) (hx : ∀ y ∈ L, x ≤ y)
    (hxb : x ≤ b) :
    List.Forall₂ (· ≤ ·) (x :: L) (List.orderedInsert (· ≤ ·) b L) := by
  induction L generalizing x with
  | nil => simpa using hxb
  | cons y L ih =>
    by_cases h : b ≤ y
    · rw [List.orderedInsert_cons, if_pos h]
      exact List.Forall₂.cons hxb (fle_refl _)
    · rw [List.orderedInsert_cons, if_neg h]
      exact List.Forall₂.cons (hx y (by simp))
        (ih hL.of_cons (fun z hz => List.rel_of_pairwise_cons hL hz) (le_of_not_ge h))

theorem insert_mono {a b : ℚ} (hab : a ≤ b) {L : List ℚ} (hL : L.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) (List.orderedInsert (· ≤ ·) a L) (List.orderedInsert (· ≤ ·) b L) := by
  induction L with
  | nil => simpa using hab
  | cons x L ih =>
    have hxL : ∀ y ∈ L, x ≤ y := fun y hy => List.rel_of_pairwise_cons hL hy
    by_cases h1 : a ≤ x
    · by_cases h2 : b ≤ x
      · rw [List.orderedInsert_cons, List.orderedInsert_cons, if_pos h1, if_pos h2]
        exact List.Forall₂.cons hab (fle_refl _)
      · rw [List.orderedInsert_cons, List.orderedInsert_cons, if_pos h1, if_neg h2]
        exact List.Forall₂.cons h1 (ins_ge hL.of_cons hxL (le_of_not_ge h2))
    · have h2 : ¬ b ≤ x := fun h => h1 (le_trans hab h)
      rw [List.orderedInsert_cons, List.orderedInsert_cons, if_neg h1, if_neg h2]
      exact List.Forall₂.cons le_rfl (ih hL.of_cons)

/-- Changing one entry upward changes the sorted list upward. -/
theorem sortQ_single {a b : ℚ} (hab : a ≤ b) (l1 l2 : List ℚ) :
    List.Forall₂ (· ≤ ·) (sortQ (l1 ++ a :: l2)) (sortQ (l1 ++ b :: l2)) := by
  rw [sortQ_congr_perm (List.perm_middle), sortQ_congr_perm (List.perm_middle), sortQ_cons,
    sortQ_cons]
  exact insert_mono hab (sortQ_sorted _)

/-- Lemma A.5: if `r ≤ s` componentwise, then `sort r ≤ sort s` componentwise. -/
theorem sortQ_mono {r s : List ℚ} (h : List.Forall₂ (· ≤ ·) r s) :
    List.Forall₂ (· ≤ ·) (sortQ r) (sortQ s) := by
  have key : Relation.ReflTransGen
      (fun u v : List ℚ => ∃ l1 l2 a b, a ≤ b ∧ u = l1 ++ a :: l2 ∧ v = l1 ++ b :: l2) r s := by
    induction h with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b l1 l2 hab _ ih =>
      refine Relation.ReflTransGen.trans (b := b :: l1) ?_ ?_
      · exact Relation.ReflTransGen.single ⟨[], l1, a, b, hab, rfl, rfl⟩
      · refine Relation.ReflTransGen.lift (b :: ·) ?_ _ _ ih
        rintro u v ⟨m1, m2, c, d, hcd, rfl, rfl⟩
        exact ⟨b :: m1, m2, c, d, hcd, rfl, rfl⟩
  clear h
  induction key with
  | refl => exact fle_refl _
  | tail _ hst ih =>
    obtain ⟨l1, l2, a, b, hab, rfl, rfl⟩ := hst
    exact fle_trans ih (sortQ_single hab l1 l2)

/-! ### Lemma A.6: folding preserves order -/

theorem fle_eraseIdx {l1 l2 : List ℚ} (h : List.Forall₂ (· ≤ ·) l1 l2) (k : ℕ) :
    List.Forall₂ (· ≤ ·) (l1.eraseIdx k) (l2.eraseIdx k) := by
  induction h generalizing k with
  | nil => simp
  | cons hab _ ih =>
    cases k with
    | zero => simpa using ‹List.Forall₂ _ _ _›
    | succ k => simpa using List.Forall₂.cons hab (ih k)

theorem fle_getElem? {r s : List ℚ} (h : List.Forall₂ (· ≤ ·) r s) {i : ℕ} {a : ℚ}
    (ha : r[i]? = some a) : ∃ a', s[i]? = some a' ∧ a ≤ a' := by
  obtain ⟨hl, hge⟩ := List.forall₂_iff_get.mp h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  exact ⟨s[i]'(by omega), by simp [show i < s.length by omega], by simpa using hge i hi (by omega)⟩

/-- Lemma A.6 (one fold): `fold_ij` preserves componentwise order. -/
theorem pairFold_mono {r s r' : List ℚ} (h : List.Forall₂ (· ≤ ·) r s) {i j : ℕ}
    (hr : pairFold r i j = some r') :
    ∃ s', pairFold s i j = some s' ∧ List.Forall₂ (· ≤ ·) r' s' := by
  unfold pairFold at hr ⊢
  by_cases hij : i = j
  · simp [hij] at hr
  · rw [if_neg hij] at hr ⊢
    cases hi : r[i]? with
    | none => simp [hi] at hr
    | some a =>
      cases hj : r[j]? with
      | none => simp [hi, hj] at hr
      | some b =>
        obtain ⟨a', hi', haa⟩ := fle_getElem? h hi
        obtain ⟨b', hj', hbb⟩ := fle_getElem? h hj
        simp only [hi, hj, Option.some.injEq] at hr
        simp only [hi', hj']
        refine ⟨_, rfl, ?_⟩
        rw [← hr]
        refine sortQ_mono (List.rel_append (fle_eraseIdx (fle_eraseIdx h _) _) ?_)
        exact List.Forall₂.cons
          (div_le_div_of_nonneg_right (min_le_min haa hbb) (by norm_num)) List.Forall₂.nil

/-- Lemma A.6: `π(r) ≤ π(s)` componentwise whenever `r ≤ s` and `π(r)` is defined. -/
theorem applyPairs_mono {r s r' : List ℚ} (h : List.Forall₂ (· ≤ ·) r s)
    (π : List (ℕ × ℕ)) (hr : applyPairs π r = some r') :
    ∃ s', applyPairs π s = some s' ∧ List.Forall₂ (· ≤ ·) r' s' := by
  induction π generalizing r s with
  | nil =>
    simp only [applyPairs, Option.some.injEq] at hr
    subst hr; exact ⟨s, rfl, h⟩
  | cons p π ih =>
    obtain ⟨i, j⟩ := p
    simp only [applyPairs] at hr
    cases hf : pairFold r i j with
    | none => simp [hf] at hr
    | some r1 =>
      rw [hf] at hr
      obtain ⟨s1, hs1, h1⟩ := pairFold_mono h hf
      obtain ⟨s', hs', h'⟩ := ih h1 hr
      exact ⟨s', by simp [applyPairs, hs1, hs'], h'⟩

/-! ### Corollary A.7: domination certificates -/

theorem perm_pair (v : List ℚ) {p q : ℕ} (hpq : p < q) (hq : q < v.length) :
    v.Perm (v[q] :: v[p]'(by omega) :: ((v.eraseIdx q).eraseIdx p)) := by
  have h1 := (List.getElem_cons_eraseIdx_perm hq).symm
  have hp : p < (v.eraseIdx q).length := by rw [List.length_eraseIdx_of_lt hq]; omega
  have h2 := (List.getElem_cons_eraseIdx_perm hp).symm
  rw [List.getElem_eraseIdx_of_lt hp hpq] at h2
  exact h1.trans (h2.cons _)

theorem pos_of_min_half {x y : ℚ} (h : 0 < min x y / 2) : 0 < x ∧ 0 < y := by
  have : 0 < min x y := by linarith
  exact lt_min_iff.mp this

theorem pairFold_sound_aux (v : List ℚ) {p q : ℕ} (hpq : p < q) (hq : q < v.length)
    (hs : RatSchedulable ((v.eraseIdx q).eraseIdx p ++ [min v[q] (v[p]'(by omega)) / 2])) :
    RatSchedulable v := by
  obtain ⟨hx, hy⟩ := pos_of_min_half (hs.1 (min v[q] (v[p]'(by omega)) / 2) (by simp))
  have h := RatSchedulable.pairFold hx hy hs
  refine RatSchedulable.perm ?_ h
  refine (List.perm_append_comm.trans ?_)
  exact (perm_pair v hpq hq).symm

/-- One fold can be undone (Lemmas A.4 and A.2): if `fold_ij(v)` is schedulable, so is `v`. -/
theorem pairFold_sound {v v' : List ℚ} {i j : ℕ} (h : pairFold v i j = some v')
    (hs : RatSchedulable v') : RatSchedulable v := by
  unfold pairFold at h
  by_cases hij : i = j
  · simp [hij] at h
  · rw [if_neg hij] at h
    cases hi : v[i]? with
    | none => simp [hi] at h
    | some a =>
      cases hj : v[j]? with
      | none => simp [hi, hj] at h
      | some b =>
        simp only [hi, hj, Option.some.injEq] at h
        subst h
        obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
        obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
        have hs1 := RatSchedulable.perm (sortQ_perm _) hs
        rcases lt_or_gt_of_ne hij with h | h
        · rw [max_eq_right h.le, min_eq_left h.le] at hs1
          rw [min_comm] at hs1
          exact pairFold_sound_aux v h hj' hs1
        · rw [max_eq_left h.le, min_eq_right h.le] at hs1
          exact pairFold_sound_aux v h hi' hs1

/-- Undoing a whole sequence of folds: if `π(v)` is defined and schedulable, so is `v`. -/
theorem applyPairs_sound {v w : List ℚ} (π : List (ℕ × ℕ)) (h : applyPairs π v = some w)
    (hs : RatSchedulable w) : RatSchedulable v := by
  induction π generalizing v with
  | nil =>
    simp only [applyPairs, Option.some.injEq] at h
    subst h; exact hs
  | cons p π ih =>
    obtain ⟨i, j⟩ := p
    simp only [applyPairs] at h
    cases hf : pairFold v i j with
    | none => simp [hf] at h
    | some v1 =>
      rw [hf] at h
      exact pairFold_sound hf (ih h)

/-- Corollary A.7 (domination certificates), stated for an arbitrary list `b` (sortedness is
not needed): if `L ≤ b` componentwise, `π(sort L)` is defined and `sort r ≤ π(sort L)`
componentwise for a schedulable `r`, then `b` is schedulable. -/
theorem dominated_sound {b L r v : List ℚ} {π : List (ℕ × ℕ)}
    (hL : List.Forall₂ (· ≤ ·) L b) (hπ : applyPairs π (sortQ L) = some v)
    (hr : RatSchedulable r) (hle : leAll (sortQ r) v = true) : RatSchedulable b := by
  have h1 := sortQ_mono hL
  obtain ⟨w, hw, hvw⟩ := applyPairs_mono h1 π hπ
  have h2 : List.Forall₂ (· ≤ ·) (sortQ r) w := fle_trans ((leAll_iff _ _).1 hle) hvw
  have h3 : RatSchedulable (sortQ b) :=
    applyPairs_sound π hw (RatSchedulable.mono h2 (RatSchedulable.perm (sortQ_perm r).symm hr))
  exact RatSchedulable.perm (sortQ_perm b) h3

end PinwheelDensity.ExactRange.Dev.FoldAux
end

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Dev.LC3

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Dev.FoldAux

/-- The schedule defined by a cyclic word. -/
def sch (w : List ℕ) : ℕ → Option ℕ := fun t => w[t % w.length]?

/-- The extended occurrence function `T(j) = t_{j mod n} + ⌊j/n⌋ N`. -/
def TT (w : List ℕ) (i j : ℕ) : ℕ :=
  (occurrences w i).getD (j % (occurrences w i).length) 0 +
    (j / (occurrences w i).length) * w.length

theorem mem_occ (w : List ℕ) (i x : ℕ) :
    x ∈ occurrences w i ↔ x < w.length ∧ w[x]? = some i := by
  simp [occurrences, List.mem_filter, List.mem_range]

theorem occ_pw (w : List ℕ) (i : ℕ) : (occurrences w i).Pairwise (· < ·) := by
  unfold occurrences
  exact List.Pairwise.filter _ (List.pairwise_lt_range)

theorem occ_lt (w : List ℕ) (i k : ℕ) (hk : k < (occurrences w i).length) :
    (occurrences w i).getD k 0 < w.length := by
  rw [List.getD_eq_getElem _ _ hk]
  exact ((mem_occ w i _).1 (List.getElem_mem hk)).1

theorem occ_mono (w : List ℕ) (i a b : ℕ) (hab : a < b) (hb : b < (occurrences w i).length) :
    (occurrences w i).getD a 0 < (occurrences w i).getD b 0 := by
  have ha : a < (occurrences w i).length := by omega
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  exact List.pairwise_iff_getElem.1 (occ_pw w i) a b ha hb hab

theorem TT_strict (w : List ℕ) (i : ℕ) (hn : 0 < (occurrences w i).length) {j k : ℕ}
    (hjk : j < k) : TT w i j < TT w i k := by
  unfold TT
  set n := (occurrences w i).length with hn'
  have h1 := occ_lt w i (j % n) (Nat.mod_lt _ hn)
  have h2 := occ_lt w i (k % n) (Nat.mod_lt _ hn)
  rcases Nat.lt_or_ge (j / n) (k / n) with h | h
  · have : (j / n + 1) * w.length ≤ (k / n) * w.length := Nat.mul_le_mul_right _ h
    nlinarith
  · have hjn : j / n = k / n := by
      have : j / n ≤ k / n := Nat.div_le_div_right hjk.le
      omega
    have hm : j % n < k % n := by
      have e1 := Nat.mod_add_div j n
      have e2 := Nat.mod_add_div k n
      rw [hjn] at e1
      have : n * (k / n) = n * (k / n) := rfl
      nlinarith
    have := occ_mono w i _ _ hm (Nat.mod_lt _ hn)
    rw [hjn]; omega

theorem TT_add (w : List ℕ) (i : ℕ) (hn : 0 < (occurrences w i).length) (j : ℕ) :
    TT w i (j + (occurrences w i).length) = TT w i j + w.length := by
  unfold TT
  set n := (occurrences w i).length
  rw [Nat.add_mod_right, Nat.add_div_right _ hn]
  ring

theorem TT_ext (w : List ℕ) (i k : ℕ) (hk : k < 2 * (occurrences w i).length)
    (hn : 0 < (occurrences w i).length) : TT w i k = extOcc w i k := by
  unfold TT extOcc
  simp only
  set n := (occurrences w i).length
  by_cases h : k < n
  · rw [if_pos h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp
  · rw [if_neg h]
    have : k = (k - n) + n := by omega
    have e : TT w i k = TT w i (k - n) + w.length := by
      conv_lhs => rw [this]
      exact TT_add w i hn _
    unfold TT at e
    rw [e, Nat.mod_eq_of_lt (by omega : k - n < n), Nat.div_eq_of_lt (by omega : k - n < n)]
    simp

theorem sch_iff (w : List ℕ) (i : ℕ) (hN : 0 < w.length) (x : ℕ) :
    sch w x = some i ↔ ∃ j, TT w i j = x ∧ 0 < (occurrences w i).length := by
  constructor
  · intro h
    have hx : x % w.length ∈ occurrences w i :=
      (mem_occ w i _).2 ⟨Nat.mod_lt _ hN, h⟩
    obtain ⟨m, hm, hmx⟩ := List.mem_iff_getElem.1 hx
    have hn : 0 < (occurrences w i).length := by omega
    refine ⟨m + (x / w.length) * (occurrences w i).length, ?_, hn⟩
    unfold TT
    set n := (occurrences w i).length
    have e1 : (m + x / w.length * n) % n = m := by
      rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hm
    have e2 : (m + x / w.length * n) / n = x / w.length := by
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hm]; simp
    rw [e1, e2, List.getD_eq_getElem _ _ hm, hmx]
    rw [mul_comm]; exact Nat.mod_add_div x w.length
  · rintro ⟨j, rfl, hn⟩
    have h1 := occ_lt w i (j % (occurrences w i).length) (Nat.mod_lt _ hn)
    have hmem : (occurrences w i).getD (j % (occurrences w i).length) 0 ∈ occurrences w i := by
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hn)]; exact List.getElem_mem _
    have := ((mem_occ w i _).1 hmem).2
    unfold sch TT
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    exact this


/-- The prefix count `F x`. -/
theorem F_spec (w : List ℕ) (i : ℕ) (hN : 0 < w.length) (hn : 0 < (occurrences w i).length)
    (x : ℕ) :
    x ≤ TT w i (cnt (sch w) i 0 x) ∧
      (0 < cnt (sch w) i 0 x → TT w i (cnt (sch w) i 0 x - 1) < x) := by
  induction x with
  | zero => simp [cnt]
  | succ x ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [cnt_succ]
    simp only [zero_add]
    by_cases h : sch w x = some i
    · obtain ⟨j, hj, -⟩ := (sch_iff w i hN x).1 h
      rw [if_pos h]
      have hjF : j = cnt (sch w) i 0 x := by
        have a1 : j ≤ cnt (sch w) i 0 x := by
          by_contra hc
          have := TT_strict w i hn (not_le.1 hc)
          omega
        have a2 : cnt (sch w) i 0 x ≤ j := by
          by_cases hz : 0 < cnt (sch w) i 0 x
          · by_contra hc
            have hle : j ≤ cnt (sch w) i 0 x - 1 := by omega
            have := h2 hz
            rcases hle.eq_or_lt with e | e
            · rw [e] at hj; omega
            · have := TT_strict w i hn e; omega
          · omega
        omega
      subst hjF
      refine ⟨?_, fun _ => ?_⟩
      · have := TT_strict w i hn (show cnt (sch w) i 0 x < cnt (sch w) i 0 x + 1 by omega); omega
      · simp only [Nat.add_sub_cancel]; omega
    · rw [if_neg h]
      refine ⟨?_, fun hp => ?_⟩
      · have : TT w i (cnt (sch w) i 0 x) ≠ x := by
          intro he; exact h ((sch_iff w i hN x).2 ⟨_, he, hn⟩)
        simp only [add_zero]
        omega
      · simp only [add_zero] at hp ⊢; have := h2 hp; omega


theorem gap_ext (w : List ℕ) (i p q : ℕ) (hn : 0 < (occurrences w i).length)
    (hNq : w.length * q ≤ (occurrences w i).length * p)
    (H : ∀ j k, j < k → k < 2 * (occurrences w i).length →
      (((TT w i k : ℕ) : ℤ) - (TT w i j : ℕ) - 1) * (q : ℤ) < ((k : ℤ) - j) * (p : ℤ)) :
    ∀ k j, j < k →
      (((TT w i k : ℕ) : ℤ) - (TT w i j : ℕ) - 1) * (q : ℤ) < ((k : ℤ) - j) * (p : ℤ) := by
  set n := (occurrences w i).length with hn'
  have hNq' : ((w.length : ℕ) : ℤ) * q ≤ (n : ℤ) * p := by exact_mod_cast hNq
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hjk
    by_cases hj : n ≤ j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + n := ⟨j - n, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + n := ⟨k - n, by omega⟩
      have := ih k' (by omega) j' (by omega)
      rw [TT_add w i hn, TT_add w i hn]
      push_cast
      linarith
    · by_cases hk : k < 2 * n
      · exact H j k hjk hk
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + n := ⟨k - n, by omega⟩
        have := ih k' (by omega) j (by omega)
        rw [TT_add w i hn]
        push_cast
        nlinarith

theorem serves_of_gap (w : List ℕ) (i p q : ℕ) (hq : 0 < q) (hg : gapTest w i p q = true)
    (t W : ℕ) : ⌊(W : ℚ) / ((p : ℚ) / q)⌋₊ ≤ cnt (sch w) i t W := by
  unfold gapTest at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hg
  obtain ⟨⟨hn1, hNq⟩, H⟩ := hg
  have hn : 0 < (occurrences w i).length := hn1
  have hN : 0 < w.length := by
    have := occ_lt w i 0 hn
    omega
  have hp : 0 < p := by
    by_contra hp
    have : p = 0 := by omega
    subst this
    have : 0 < w.length * q := Nat.mul_pos hN hq
    omega
  have H' : ∀ j k, j < k → k < 2 * (occurrences w i).length →
      (((TT w i k : ℕ) : ℤ) - (TT w i j : ℕ) - 1) * (q : ℤ) < ((k : ℤ) - j) * (p : ℤ) := by
    intro j k hjk hk
    have := H k hk j hjk
    rw [TT_ext w i k hk hn, TT_ext w i j (by omega) hn]
    exact this
  have G := gap_ext w i p q hn hNq H'
  -- shift
  have hshift : cnt (sch w) i t W = cnt (sch w) i (t + w.length) W := by
    unfold cnt
    congr 1
    apply List.filter_congr
    intro k _
    have : t + w.length + k = (t + k) + w.length := by ring
    have e : sch w (t + w.length + k) = sch w (t + k) := by
      unfold sch
      rw [this, Nat.add_mod_right]
    simp only [e]
  rw [hshift]
  set u := t + w.length with hu
  have hadd := cnt_add (sch w) i 0 u W
  simp only [zero_add] at hadd
  obtain ⟨hF1, hF2⟩ := F_spec w i hN hn u
  obtain ⟨hK1, hK2⟩ := F_spec w i hN hn (u + W)
  have hFpos : 0 < cnt (sch w) i 0 u := by
    by_contra hz
    have h0 : cnt (sch w) i 0 u = 0 := by omega
    rw [h0] at hF1
    have := occ_lt w i 0 hn
    simp only [TT, Nat.zero_mod, Nat.zero_div, zero_mul, add_zero] at hF1
    omega
  have hj := hF2 hFpos
  set Fu := cnt (sch w) i 0 u
  set Fk := cnt (sch w) i 0 (u + W)
  set c := cnt (sch w) i u W
  have hGG := G Fk (Fu - 1) (by omega)
  have e1 : ((Fk : ℤ) - ((Fu - 1 : ℕ) : ℤ)) = (c : ℤ) + 1 := by
    have : Fu - 1 + 1 = Fu := by omega
    omega
  rw [e1] at hGG
  have h3 : (W : ℤ) ≤ ((TT w i Fk : ℕ) : ℤ) - (TT w i (Fu - 1) : ℕ) - 1 := by omega
  have h4 : (W : ℤ) * q < ((c : ℤ) + 1) * p := by
    have : (W : ℤ) * q ≤ (((TT w i Fk : ℕ) : ℤ) - (TT w i (Fu - 1) : ℕ) - 1) * q :=
      mul_le_mul_of_nonneg_right h3 (by exact_mod_cast hq.le)
    linarith
  have h5 : W * q < (c + 1) * p := by exact_mod_cast h4
  have h6 : (W : ℚ) / ((p : ℚ) / q) < (c : ℚ) + 1 := by
    have hpq : (0 : ℚ) < p := by exact_mod_cast hp
    have hqq : (0 : ℚ) < q := by exact_mod_cast hq
    rw [div_div_eq_mul_div, div_lt_iff₀ hpq]
    exact_mod_cast h5
  have h7 : ⌊(W : ℚ) / ((p : ℚ) / q)⌋₊ < c + 1 := by
    rw [Nat.floor_lt (by positivity)]
    exact_mod_cast h6
  omega

end PinwheelDensity.ExactRange.Dev.LC3
end

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Dev.LC3

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Dev.FoldAux

abbrev F2 (l m : List ℚ) : Prop := List.Forall₂ (· ≤ ·) l m

/-! ### Lemma C.1 -/

theorem wordServes_sched {w : List ℕ} {r : List ℚ} (h : wordServes w r = true) :
    RatSchedulable r := by
  unfold wordServes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨-, h⟩ := h
  have key : ∀ i (hi : i < r.length), 0 < r[i] ∧ gapTest w i r[i].num.toNat r[i].den = true := by
    intro i hi
    have := h i hi
    simp only [List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  refine ⟨?_, sch w, fun i hi => ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    exact (key i hi).1
  · obtain ⟨hpos, hg⟩ := key i hi
    intro t W
    have hnum : ((r[i].num.toNat : ℕ) : ℚ) = (r[i].num : ℚ) := by
      have : 0 ≤ r[i].num := Rat.num_nonneg.2 hpos.le
      exact_mod_cast Int.toNat_of_nonneg this
    have := serves_of_gap w i r[i].num.toNat r[i].den r[i].den_pos hg t W
    rw [hnum, Rat.num_div_den] at this
    exact this


end PinwheelDensity.ExactRange.Dev.LC3
end

-- ===== Solutions/Lib/Glue.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.Glue

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover
open PinwheelDensity.ExactRange.Dev.FoldAux

theorem inRegion_full (n a b : ℕ) (d : List ℚ) (hl : d.length = n)
    (hd : ∀ x ∈ d, 0 < x ∧ x ≤ (a : ℚ) / b) : InRegion (fullR n a b) d := by
  unfold InRegion fullR
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hl], ?_⟩
  intro i h1 h2
  simp only [List.get_eq_getElem, List.getElem_replicate]
  have hx := hd d[i] (List.getElem_mem h2)
  refine ⟨?_, ?_⟩
  · unfold QB.Lo; simp only [if_true]; simpa using hx.1
  · unfold QB.Up; simp only [Bool.false_eq_true, if_false]; exact hx.2

/-- Sorting densities in decreasing order. -/
def sortD (l : List ℚ) : List ℚ := l.insertionSort (fun a b => b ≤ a)

theorem sortD_perm (l : List ℚ) : (sortD l).Perm l := List.perm_insertionSort _ l

theorem sortD_sorted (l : List ℚ) : (sortD l).Pairwise (· ≥ ·) := by
  have := List.pairwise_insertionSort (fun a b : ℚ => b ≤ a) l
  exact this

theorem recip_map_perm {l l' : List ℚ} (h : l.Perm l') :
    (l.map fun x => 1 / x).Perm (l'.map fun x => 1 / x) := h.map _

/-- One fold step: from the schedulability of the folded vector to the original. -/
theorem fold_step (d0 : List ℚ) (y z : ℚ) (hz : 0 < z) (hzy : z ≤ y)
    (h : RatSchedulable ((sortD (d0 ++ [2 * y])).map fun x => 1 / x)) :
    RatSchedulable ((d0 ++ [y, z]).map fun x => 1 / x) := by
  have hy : 0 < y := lt_of_lt_of_le hz hzy
  have h1 : RatSchedulable ((d0 ++ [2 * y]).map fun x => 1 / x) :=
    RatSchedulable.perm (recip_map_perm (sortD_perm _)) h
  have e1 : min (1 / y) (1 / z) / 2 = 1 / (2 * y) := by
    rw [min_eq_left (one_div_le_one_div_of_le hz hzy)]
    field_simp
  have h2 : RatSchedulable (d0.map (fun x => 1 / x) ++ [min (1 / y) (1 / z) / 2]) := by
    rw [e1]; simpa using h1
  have := RatSchedulable.pairFold (by positivity) (by positivity) h2
  simpa using this

theorem take_sum_last (L : List ℚ) (k : ℕ) (hL : L.length = k + 1) :
    (L.take k).sum + L[k] = L.sum := by
  rw [← List.sum_take_succ, List.take_of_length_le (by omega)]

/-- The potential-domain fold induction for bound `B`, maximal density `1/m`, base dimension
`N`: the base potential domain is covered, and `2 B m ≤ N` keeps folded densities `≤ 1/m`. -/
theorem pot_fold (N m Bn Bd : ℕ) (hBd : 0 < Bd) (hm : 0 < m) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hbase : Covered RatSchedulable ⟨N, Bn, Bd, true⟩ (fullR N 1 m)) :
    ∀ k (d : List ℚ), d.length = k + N → d.Pairwise (· ≥ ·) →
      (∀ x ∈ d, 0 < x ∧ x ≤ 1 / (m : ℚ)) → (d.take (k + N - 1)).sum ≤ (Bn : ℚ) / Bd →
      RatSchedulable (d.map fun x => 1 / x) := by
  intro k
  induction k with
  | zero =>
    intro d hl hs hd hp
    rw [zero_add] at hl hp
    refine hbase d ⟨hl, hs, fun x hx => (hd x hx).1, ?_⟩ (inRegion_full N 1 m d hl (by simpa using hd))
    simpa using hp
  | succ k ih =>
    intro d hl hs hd hp
    -- split d = d0 ++ [y, z]
    set d0 := d.take (k + N - 1) with hd0
    have hlen : k + N - 1 + 2 = d.length := by omega
    have hy' : k + N - 1 < d.length := by omega
    have hz' : k + N < d.length := by omega
    set y := d[k + N - 1] with hydef
    set z := d[k + N] with hzdef
    have hsplit : d = d0 ++ [y, z] := by
      have e1 : d.drop (k + N - 1) = y :: d.drop (k + N) := by
        rw [List.drop_eq_getElem_cons hy']
        congr 2; omega
      have e2 : d.drop (k + N) = z :: d.drop (k + N + 1) := List.drop_eq_getElem_cons hz'
      have e3 : d.drop (k + N + 1) = [] := List.drop_eq_nil_of_le (by omega)
      conv_lhs => rw [← List.take_append_drop (k + N - 1) d]
      rw [e1, e2, e3]
    have hzy : z ≤ y := List.pairwise_iff_getElem.1 hs _ _ hy' hz' (by omega)
    have hzpos : 0 < z := (hd z (List.getElem_mem _)).1
    -- every entry of d0 is ≥ y
    have hge : ∀ x ∈ d.take (k + N), y ≤ x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      simp only [List.getElem_take]
      simp at hj
      rcases (show j ≤ k + N - 1 by omega).lt_or_eq with hlt | heq
      · exact List.pairwise_iff_getElem.1 hs _ _ (by omega) hy' hlt
      · simp [heq, hydef]
    have hsum : (d.take (k + N)).sum ≤ (Bn : ℚ) / Bd := by
      have : k + 1 + N - 1 = k + N := by omega
      rw [this] at hp; exact hp
    -- (k + N) y ≤ sum ≤ B
    have hyB : ((k + N : ℕ) : ℚ) * y ≤ (Bn : ℚ) / Bd := by
      have h1 := List.card_nsmul_le_sum (d.take (k + N)) y hge
      have hl2 : (d.take (k + N)).length = k + N := by simp; omega
      rw [hl2, nsmul_eq_mul] at h1
      linarith
    have h2y : 2 * y ≤ 1 / (m : ℚ) := by
      have hBdQ : (0 : ℚ) < Bd := by exact_mod_cast hBd
      have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
      have hBm' : 2 * (Bn : ℚ) * m ≤ N * Bd := by exact_mod_cast hBm
      have hkN : (N : ℚ) ≤ ((k + N : ℕ) : ℚ) := by push_cast; linarith [(Nat.cast_nonneg k : (0:ℚ) ≤ k)]
      rw [le_div_iff₀ hBdQ] at hyB
      rw [le_div_iff₀ hmQ]
      have hypos : 0 ≤ y := le_of_lt (lt_of_lt_of_le hzpos hzy)
      have hNQ : (2 : ℚ) ≤ N := by exact_mod_cast hN
      have hNB : (0 : ℚ) < N * Bd := by positivity
      have h3 : (N : ℚ) * y * Bd ≤ Bn := by
        refine le_trans ?_ hyB
        have : (0 : ℚ) ≤ y * Bd := by positivity
        nlinarith
      have h4 : ((N : ℚ) * Bd) * (2 * y * m) ≤ ((N : ℚ) * Bd) * 1 := by nlinarith
      have := le_of_mul_le_mul_left h4 hNB
      linarith
    -- the folded vector
    set L := sortD (d0 ++ [2 * y]) with hL
    have hLperm := sortD_perm (d0 ++ [2 * y])
    have hLlen : L.length = k + N := by rw [hLperm.length_eq]; simp [hd0]; omega
    have hLmem : ∀ x ∈ L, (0 < x ∧ x ≤ 1 / (m : ℚ)) ∧ y ≤ x := by
      intro x hx
      rw [hLperm.mem_iff, List.mem_append] at hx
      rcases hx with hx | hx
      · have hxd : x ∈ d := List.mem_of_mem_take hx
        refine ⟨hd x hxd, hge x ?_⟩
        exact List.take_subset_take_left _ (by omega) hx
      · simp at hx; subst hx
        have hypos : 0 < y := lt_of_lt_of_le hzpos hzy
        exact ⟨⟨by linarith, h2y⟩, by linarith⟩
    have hLpot : (L.take (k + N - 1)).sum ≤ (Bn : ℚ) / Bd := by
      have hlast := take_sum_last L (k + N - 1) (by omega)
      have hLsum : L.sum = d0.sum + 2 * y := by rw [hLperm.sum_eq]; simp
      have hyle : y ≤ L[k + N - 1] := (hLmem _ (List.getElem_mem _)).2
      have hd0s : d0.sum + y = (d.take (k + N)).sum := by
        have := take_sum_last (d.take (k + N)) (k + N - 1) (by simp; omega)
        rw [List.take_take, min_eq_left (by omega)] at this
        rw [← this, hd0]
        simp [hydef]
      linarith
    have hrec := ih L hLlen (sortD_sorted _) (fun x hx => (hLmem x hx).1) hLpot
    rw [hsplit]
    exact fold_step d0 y z hzpos hzy hrec

end PinwheelDensity.ExactRange.Cover.Glue
end

-- ===== Solutions/Lib/Glue4.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.Glue

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover
open PinwheelDensity.ExactRange.Dev.FoldAux

theorem full_le (n a b : ℕ) (d : List ℚ) (h : InRegion (fullR n a b) d) :
    ∀ x ∈ d, x ≤ (a : ℚ) / b := by
  intro x hx
  unfold InRegion fullR at h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [List.forall₂_iff_get] at h
  have hl : j < (List.replicate n ((⟨0, 1, true⟩ : QB), (⟨a, b, false⟩ : QB))).length := by
    rw [h.1]; exact hj
  have := (h.2 j hl hj).2
  simp only [List.get_eq_getElem, List.getElem_replicate] at this
  unfold QB.Up at this
  simpa using this

theorem headD_eq (L : List ℚ) (h : 0 < L.length) : L.headD 0 = L[0] := by
  cases L with
  | nil => simp at h
  | cons a t => simp

/-- One fold from the potential domain of dimension `N+1` lands in the refined domain `F_N`:
potential at most `B` and density at most `B` plus half the largest entry. -/
theorem fold_once (N m Bn Bd : ℕ) (hBd : 0 < Bd) (hm : 0 < m) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hF : ∀ L : List ℚ, L.length = N → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd → L.sum ≤ (Bn : ℚ) / Bd + L.headD 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x)) :
    Covered RatSchedulable ⟨N + 1, Bn, Bd, true⟩ (fullR (N + 1) 1 m) := by
  intro d hmem hreg
  obtain ⟨hl, hs, hpos, hp⟩ := hmem
  change d.length = N + 1 at hl
  simp only [Nat.add_sub_cancel, if_true] at hp
  have hle := full_le _ 1 m d hreg
  have hd : ∀ x ∈ d, 0 < x ∧ x ≤ 1 / (m : ℚ) := fun x hx => ⟨hpos x hx, by simpa using hle x hx⟩
  set d0 := d.take (N - 1) with hd0
  have hy' : N - 1 < d.length := by omega
  have hz' : N < d.length := by omega
  set y := d[N - 1] with hydef
  set z := d[N] with hzdef
  have hsplit : d = d0 ++ [y, z] := by
    have e1 : d.drop (N - 1) = y :: d.drop N := by
      rw [List.drop_eq_getElem_cons hy']
      congr 2; omega
    have e2 : d.drop N = z :: d.drop (N + 1) := List.drop_eq_getElem_cons hz'
    have e3 : d.drop (N + 1) = [] := List.drop_eq_nil_of_le (by omega)
    conv_lhs => rw [← List.take_append_drop (N - 1) d]
    rw [e1, e2, e3]
  have hzy : z ≤ y := List.pairwise_iff_getElem.1 hs _ _ hy' hz' (by omega)
  have hzpos : 0 < z := (hd z (List.getElem_mem _)).1
  have hypos : 0 < y := lt_of_lt_of_le hzpos hzy
  have hge : ∀ x ∈ d.take N, y ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_take]
    simp at hj
    rcases (show j ≤ N - 1 by omega).lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 hs _ _ (by omega) hy' hlt
    · simp [heq, hydef]
  have hyB : (N : ℚ) * y ≤ (Bn : ℚ) / Bd := by
    have h1 := List.card_nsmul_le_sum (d.take N) y hge
    have hl2 : (d.take N).length = N := by simp; omega
    rw [hl2, nsmul_eq_mul] at h1
    linarith
  have h2y : 2 * y ≤ 1 / (m : ℚ) := by
    have hBdQ : (0 : ℚ) < Bd := by exact_mod_cast hBd
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    have hBm' : 2 * (Bn : ℚ) * m ≤ N * Bd := by exact_mod_cast hBm
    rw [le_div_iff₀ hBdQ] at hyB
    rw [le_div_iff₀ hmQ]
    have hNQ : (2 : ℚ) ≤ N := by exact_mod_cast hN
    have hNB : (0 : ℚ) < N * Bd := by positivity
    have h3 : (N : ℚ) * y * Bd ≤ Bn := hyB
    have h4 : ((N : ℚ) * Bd) * (2 * y * m) ≤ ((N : ℚ) * Bd) * 1 := by nlinarith
    have := le_of_mul_le_mul_left h4 hNB
    linarith
  set L := sortD (d0 ++ [2 * y]) with hL
  have hLperm := sortD_perm (d0 ++ [2 * y])
  have hLlen : L.length = N := by rw [hLperm.length_eq]; simp [hd0]; omega
  have hLmem : ∀ x ∈ L, (0 < x ∧ x ≤ 1 / (m : ℚ)) ∧ y ≤ x := by
    intro x hx
    rw [hLperm.mem_iff, List.mem_append] at hx
    rcases hx with hx | hx
    · have hxd : x ∈ d := List.mem_of_mem_take hx
      refine ⟨hd x hxd, hge x ?_⟩
      exact List.take_subset_take_left _ (by omega) hx
    · simp at hx; subst hx
      exact ⟨⟨by linarith, h2y⟩, by linarith⟩
  have hLsum : L.sum = d0.sum + 2 * y := by rw [hLperm.sum_eq]; simp
  have hd0s : d0.sum + y = (d.take N).sum := by
    have := take_sum_last (d.take N) (N - 1) (by simp; omega)
    rw [List.take_take, min_eq_left (by omega)] at this
    rw [← this, hd0]
    simp [hydef]
  have hLpot : (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd := by
    have hlast := take_sum_last L (N - 1) (by omega)
    have hyle : y ≤ L[N - 1] := (hLmem _ (List.getElem_mem _)).2
    linarith
  have hLs := sortD_sorted (d0 ++ [2 * y])
  have hhead : 2 * y ≤ L.headD 0 := by
    have h2mem : 2 * y ∈ L := hLperm.mem_iff.2 (by simp)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 h2mem
    have h0 : 0 < L.length := by omega
    have hhd : L.headD 0 = L[0] := headD_eq L h0
    rw [hhd, ← hjeq]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; exact le_refl _
    · exact List.pairwise_iff_getElem.1 hLs _ _ h0 hj hj0
  have hLhalf : L.sum ≤ (Bn : ℚ) / Bd + L.headD 0 / 2 := by
    rw [hLsum]; linarith
  have hrec := hF L hLlen hLs (fun x hx => (hLmem x hx).1) hLpot hLhalf
  rw [hsplit]
  exact fold_step d0 y z hzpos hzy hrec

/-- **Guarantee from density covers and the refined fold domain** `F_N`. -/
theorem guarantee_of_covers_F (m Bn Bd N : ℕ) (hm : 1 ≤ m) (hBd : 0 < Bd) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hD : ∀ n, 1 ≤ n → n ≤ N → Covered RatSchedulable ⟨n, Bn, Bd, false⟩ (fullR n 1 m))
    (hF : ∀ L : List ℚ, L.length = N → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd → L.sum ≤ (Bn : ℚ) / Bd + L.headD 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x)) :
    Guarantee m ((Bn : ℚ) / Bd) :=
  guarantee_of_covers m Bn Bd (N + 1) hm hBd (by omega) (by nlinarith)
    (fun n h1 h2 => hD n h1 (by omega)) (fold_once N m Bn Bd hBd (by omega) hN hBm hF)

end PinwheelDensity.ExactRange.Cover.Glue
end

-- ===== Solutions/Lib/Glue5.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.Glue

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover
open PinwheelDensity.ExactRange.Dev.FoldAux

theorem second_ge (L : List ℚ) (hs : L.Pairwise (· ≥ ·)) (hlen : 2 ≤ L.length) (c : ℚ)
    (hc : 2 ≤ L.countP (fun x => decide (c ≤ x))) : c ≤ L.getD 1 0 := by
  match L, hs, hlen, hc with
  | x0 :: x1 :: t, hs, _, hc =>
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_contra hlt
    have hlt : x1 < c := not_le.1 hlt
    have ht : ∀ z ∈ t, z ≤ x1 := by
      intro z hz
      have := List.pairwise_cons.1 (List.pairwise_cons.1 hs).2
      exact this.1 z hz
    have h0 : t.countP (fun x => decide (c ≤ x)) = 0 := by
      rw [List.countP_eq_zero]
      intro z hz
      have := ht z hz
      simp only [decide_eq_true_eq, not_le]
      linarith
    have h1 : ¬ c ≤ x1 := not_le.2 hlt
    simp only [List.countP_cons, h0, decide_eq_true_eq, h1, if_false] at hc
    split_ifs at hc <;> omega

/-- Fold-or-direct: a ten-task potential point is either balanced (`d₁ < 2 d_N`), handled directly,
or folds to a nine-task point with density at most `B` plus half the *second* largest entry. -/
theorem fold_bal (N m Bn Bd : ℕ) (hBd : 0 < Bd) (hm : 0 < m) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hF : ∀ L : List ℚ, L.length = N → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd → L.sum ≤ (Bn : ℚ) / Bd + L.getD 1 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x))
    (hB : ∀ d : List ℚ, d.length = N + 1 → d.Pairwise (· ≥ ·) → (∀ x ∈ d, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (d.take N).sum ≤ (Bn : ℚ) / Bd → d.headD 0 < 2 * d.getD (N - 1) 0 →
      RatSchedulable (d.map fun x => 1 / x)) :
    Covered RatSchedulable ⟨N + 1, Bn, Bd, true⟩ (fullR (N + 1) 1 m) := by
  intro d hmem hreg
  obtain ⟨hl, hs, hpos, hp⟩ := hmem
  change d.length = N + 1 at hl
  simp only [Nat.add_sub_cancel, if_true] at hp
  have hle := full_le _ 1 m d hreg
  have hd : ∀ x ∈ d, 0 < x ∧ x ≤ 1 / (m : ℚ) := fun x hx => ⟨hpos x hx, by simpa using hle x hx⟩
  have hy' : N - 1 < d.length := by omega
  have hz' : N < d.length := by omega
  have hyD : d.getD (N - 1) 0 = d[N - 1] := by
    rw [List.getD_eq_getElem _ _ hy']
  by_cases hbal : d.headD 0 < 2 * d.getD (N - 1) 0
  · exact hB d hl hs hd hp hbal
  have hbal : 2 * d.getD (N - 1) 0 ≤ d.headD 0 := not_lt.1 hbal
  set d0 := d.take (N - 1) with hd0
  set y := d[N - 1] with hydef
  set z := d[N] with hzdef
  rw [hyD] at hbal
  have hsplit : d = d0 ++ [y, z] := by
    have e1 : d.drop (N - 1) = y :: d.drop N := by
      rw [List.drop_eq_getElem_cons hy']
      congr 2; omega
    have e2 : d.drop N = z :: d.drop (N + 1) := List.drop_eq_getElem_cons hz'
    have e3 : d.drop (N + 1) = [] := List.drop_eq_nil_of_le (by omega)
    conv_lhs => rw [← List.take_append_drop (N - 1) d]
    rw [e1, e2, e3]
  have hzy : z ≤ y := List.pairwise_iff_getElem.1 hs _ _ hy' hz' (by omega)
  have hzpos : 0 < z := (hd z (List.getElem_mem _)).1
  have hypos : 0 < y := lt_of_lt_of_le hzpos hzy
  have hge : ∀ x ∈ d.take N, y ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_take]
    simp at hj
    rcases (show j ≤ N - 1 by omega).lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 hs _ _ (by omega) hy' hlt
    · simp [heq, hydef]
  have hyB : (N : ℚ) * y ≤ (Bn : ℚ) / Bd := by
    have h1 := List.card_nsmul_le_sum (d.take N) y hge
    have hl2 : (d.take N).length = N := by simp; omega
    rw [hl2, nsmul_eq_mul] at h1
    linarith
  have h2y : 2 * y ≤ 1 / (m : ℚ) := by
    have hBdQ : (0 : ℚ) < Bd := by exact_mod_cast hBd
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    have hBm' : 2 * (Bn : ℚ) * m ≤ N * Bd := by exact_mod_cast hBm
    rw [le_div_iff₀ hBdQ] at hyB
    rw [le_div_iff₀ hmQ]
    have hNQ : (2 : ℚ) ≤ N := by exact_mod_cast hN
    have hNB : (0 : ℚ) < N * Bd := by positivity
    have h3 : (N : ℚ) * y * Bd ≤ Bn := hyB
    have h4 : ((N : ℚ) * Bd) * (2 * y * m) ≤ ((N : ℚ) * Bd) * 1 := by nlinarith
    have := le_of_mul_le_mul_left h4 hNB
    linarith
  set L := sortD (d0 ++ [2 * y]) with hL
  have hLperm := sortD_perm (d0 ++ [2 * y])
  have hLlen : L.length = N := by rw [hLperm.length_eq]; simp [hd0]; omega
  have hLmem : ∀ x ∈ L, (0 < x ∧ x ≤ 1 / (m : ℚ)) ∧ y ≤ x := by
    intro x hx
    rw [hLperm.mem_iff, List.mem_append] at hx
    rcases hx with hx | hx
    · have hxd : x ∈ d := List.mem_of_mem_take hx
      refine ⟨hd x hxd, hge x ?_⟩
      exact List.take_subset_take_left _ (by omega) hx
    · simp at hx; subst hx
      exact ⟨⟨by linarith, h2y⟩, by linarith⟩
  have hLsum : L.sum = d0.sum + 2 * y := by rw [hLperm.sum_eq]; simp
  have hd0s : d0.sum + y = (d.take N).sum := by
    have := take_sum_last (d.take N) (N - 1) (by simp; omega)
    rw [List.take_take, min_eq_left (by omega)] at this
    rw [← this, hd0]
    simp [hydef]
  have hLpot : (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd := by
    have hlast := take_sum_last L (N - 1) (by omega)
    have hyle : y ≤ L[N - 1] := (hLmem _ (List.getElem_mem _)).2
    linarith
  have hLs := sortD_sorted (d0 ++ [2 * y])
  have hd0head : d.headD 0 ∈ d0 := by
    have h0 : 0 < d.length := by omega
    rw [headD_eq d h0, hd0]
    have hm0 : (d.take (N - 1))[0]'(by simp; omega) ∈ d.take (N - 1) := List.getElem_mem _
    simpa [List.getElem_take] using hm0
  have hcnt : 2 ≤ L.countP (fun x => decide (2 * y ≤ x)) := by
    rw [hLperm.countP_eq, List.countP_append]
    have h1 : 0 < d0.countP (fun x => decide (2 * y ≤ x)) :=
      List.countP_pos_iff.2 ⟨_, hd0head, by simpa using hbal⟩
    have h2 : [2 * y].countP (fun x => decide (2 * y ≤ x)) = 1 := by simp
    omega
  have hsecond : 2 * y ≤ L.getD 1 0 := second_ge L hLs (by omega) _ hcnt
  have hLhalf : L.sum ≤ (Bn : ℚ) / Bd + L.getD 1 0 / 2 := by
    rw [hLsum]; linarith
  have hrec := hF L hLlen hLs (fun x hx => (hLmem x hx).1) hLpot hLhalf
  rw [hsplit]
  exact fold_step d0 y z hzpos hzy hrec

/-- **Guarantee from density covers, the second-entry fold domain and the balanced domain.** -/
theorem guarantee_of_covers_FB (m Bn Bd N : ℕ) (hm : 1 ≤ m) (hBd : 0 < Bd) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hD : ∀ n, 1 ≤ n → n ≤ N → Covered RatSchedulable ⟨n, Bn, Bd, false⟩ (fullR n 1 m))
    (hF : ∀ L : List ℚ, L.length = N → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd → L.sum ≤ (Bn : ℚ) / Bd + L.getD 1 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x))
    (hB : ∀ d : List ℚ, d.length = N + 1 → d.Pairwise (· ≥ ·) → (∀ x ∈ d, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (d.take N).sum ≤ (Bn : ℚ) / Bd → d.headD 0 < 2 * d.getD (N - 1) 0 →
      RatSchedulable (d.map fun x => 1 / x)) :
    Guarantee m ((Bn : ℚ) / Bd) :=
  guarantee_of_covers m Bn Bd (N + 1) hm hBd (by omega) (by nlinarith)
    (fun n h1 h2 => hD n h1 (by omega)) (fold_bal N m Bn Bd hBd (by omega) hN hBm hF hB)

end PinwheelDensity.ExactRange.Cover.Glue
end


open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution (m Bn Bd N : ℕ) (hm : 1 ≤ m) (hBd : 0 < Bd) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hD : ∀ n, 1 ≤ n → n ≤ N → Covered RatSchedulable ⟨n, Bn, Bd, false⟩ (fullR n 1 m))
    (hF : ∀ L : List ℚ, L.length = N → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd → L.sum ≤ (Bn : ℚ) / Bd + L.getD 1 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x))
    (hB : ∀ d : List ℚ, d.length = N + 1 → d.Pairwise (· ≥ ·) → (∀ x ∈ d, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (d.take N).sum ≤ (Bn : ℚ) / Bd → d.headD 0 < 2 * d.getD (N - 1) 0 →
      RatSchedulable (d.map fun x => 1 / x)) :
    Guarantee m ((Bn : ℚ) / Bd) :=
  PinwheelDensity.ExactRange.Cover.Glue.guarantee_of_covers_FB m Bn Bd N hm hBd hN hBm hD hF hB

