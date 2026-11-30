-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.chunk_sound_gen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:45:46.021542+00:00
-- url     : https://prove2.me/submissions/25ff223a-9ea3-4bcb-836f-51fed57efe3b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_c8.hex_0f.Def_PinwheelDensity_ExactRange_cellOf
import Definitions.hex_44.hex_57.Def_PinwheelDensity_ExactRange_checkRun
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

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

-- ===== Solutions/Lib/WordSound.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.WS

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover
open PinwheelDensity.ExactRange.Dev.FoldAux PinwheelDensity.ExactRange.Dev.LC3

theorem frc_eq {α : Sort _} (x : ℕ) (k : ℕ → α) : frc x k = k x := by
  cases x <;> rfl

/-- List-level gap scan. -/
def scanW (i un ud C : ℕ) (op : Bool) (fin : ℕ → ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], t, k, M => fin t k M
  | a :: W, t, k, M =>
    cond (Nat.beq a i)
      (cond (gapOK un ud C op t k M) (scanW i un ud C op fin W (t + 1) (k + 1) (gapMin un ud C t k M)) 0)
      (scanW i un ud C op fin W (t + 1) k M)

theorem scanC_succ (i un ud C : ℕ) (op : Bool) (rest : ℕ → ℕ → ℕ → ℕ) (f c t k M : ℕ) :
    scanC i un ud C op rest (f + 1) c t k M =
      cond (Nat.blt c 16) (rest t k M)
        (cond (Nat.beq (c % 16) i)
          (cond (gapOK un ud C op t k M)
            (scanC i un ud C op rest f (c / 16) (t + 1) (k + 1) (gapMin un ud C t k M)) 0)
          (scanC i un ud C op rest f (c / 16) (t + 1) k M)) := by
  unfold scanC
  simp only [frc_eq]
  rfl

theorem scanC_eq (i un ud C : ℕ) (op : Bool) (fin : ℕ → ℕ → ℕ → ℕ) (W : List ℕ) :
    ∀ f c t k M, scanC i un ud C op (scanW i un ud C op fin W) f c t k M =
      scanW i un ud C op fin (decodeChunk f c ++ W) t k M := by
  intro f
  induction f with
  | zero => intro c t k M; rfl
  | succ f ih =>
    intro c t k M
    rw [scanC_succ]
    simp only [decodeChunk]
    cases h : Nat.blt c 16
    · simp only [cond_false, List.cons_append, scanW]
      cases Nat.beq (c % 16) i
      · simp only [cond_false]
        exact ih _ _ _ _
      · simp only [cond_true]
        cases gapOK un ud C op t k M
        · rfl
        · simp only [cond_true]
          exact ih _ _ _ _
    · rfl

theorem scanL_eq (i un ud C : ℕ) (op : Bool) (fin : ℕ → ℕ → ℕ → ℕ) :
    ∀ cs t k M, scanL i un ud C op fin cs t k M = scanW i un ud C op fin (decodeWord cs) t k M := by
  intro cs
  induction cs with
  | nil => intro t k M; rfl
  | cons c cs ih =>
    intro t k M
    show scanC i un ud C op (scanL i un ud C op fin cs) 64 c t k M = _
    have : scanL i un ud C op fin cs = scanW i un ud C op fin (decodeWord cs) := by
      funext t k M; exact ih t k M
    rw [this, scanC_eq]
    rfl

theorem scanW_append (i un ud C : ℕ) (op : Bool) (fin : ℕ → ℕ → ℕ → ℕ) (W2 : List ℕ) :
    ∀ W1 t k M, scanW i un ud C op (scanW i un ud C op fin W2) W1 t k M =
      scanW i un ud C op fin (W1 ++ W2) t k M := by
  intro W1
  induction W1 with
  | nil => intro t k M; rfl
  | cons a W ih =>
    intro t k M
    simp only [scanW, List.cons_append, ih]

/-- The final continuation. -/
def fin0 : ℕ → ℕ → ℕ → ℕ := fun _ k _ => Nat.add k 1

theorem scan2_eq (i un ud C : ℕ) (op : Bool) (cs : List ℕ) :
    scan2 i un ud C op cs = scanW i un ud C op fin0 (decodeWord cs ++ decodeWord cs) 0 0 0 := by
  unfold scan2
  rw [scanL_eq]
  have : scanL i un ud C op (fun _ k _ => Nat.add k 1) cs = scanW i un ud C op fin0 (decodeWord cs) := by
    funext t k M; rw [scanL_eq]; rfl
  rw [this, scanW_append]

/-- The relation used by the scan: `≤` if `op`, `<` otherwise. -/
def rel (op : Bool) (x y : ℕ) : Prop := if op then x ≤ y else x < y

theorem rel_mono {op : Bool} {x y z : ℕ} (h : rel op x y) (hyz : y ≤ z) : rel op x z := by
  unfold rel at *
  cases op <;> simp at * <;> omega

theorem gapOK_rel {un ud C : ℕ} {op : Bool} {t k M : ℕ} (h : gapOK un ud C op t k M = true)
    (hk : k ≠ 0) : rel op (un * t + ud * (C - k)) (un + M) := by
  unfold gapOK at h
  have hk' : Nat.beq k 0 = false := by
    cases k with
    | zero => exact absurd rfl hk
    | succ _ => rfl
  rw [hk', Bool.false_or] at h
  unfold rel
  cases op
  · simp only [cond_false] at h
    simpa [Nat.blt_eq] using h
  · simp only [cond_true] at h
    simpa [Nat.ble_eq] using h

theorem gapMin_le_M {un ud C t k M : ℕ} (hk : k ≠ 0) : gapMin un ud C t k M ≤ M := by
  unfold gapMin
  have hk' : Nat.beq k 0 = false := by
    cases k with
    | zero => exact absurd rfl hk
    | succ _ => rfl
  rw [hk']
  simp only [cond_false]
  cases h : Nat.ble M (Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k)))
  · simp only [cond_false]
    have h' : ¬ M ≤ Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k)) := by
      intro hle; rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
    omega
  · simp

theorem gapMin_le_h (un ud C t k M : ℕ) :
    gapMin un ud C t k M ≤ un * t + ud * (C - k) := by
  unfold gapMin
  cases hk : Nat.beq k 0
  · simp only [cond_false]
    cases h : Nat.ble M (Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k)))
    · simp only [cond_false]; exact le_refl _
    · simp only [cond_true]
      have := Nat.le_of_ble_eq_true h
      exact this
  · simp only [cond_true]; exact le_refl _

theorem occFrom_cons (i a : ℕ) (W : List ℕ) (t : ℕ) :
    occFrom i (a :: W) t = cond (Nat.beq a i) (t :: occFrom i W (t + 1)) (occFrom i W (t + 1)) := rfl

/-- The scan invariant. -/
theorem scanW_inv (i un ud C : ℕ) (op : Bool) :
    ∀ (W : List ℕ) (t k M : ℕ), scanW i un ud C op fin0 W t k M ≠ 0 →
      scanW i un ud C op fin0 W t k M = k + (occFrom i W t).length + 1 ∧
      (∀ b (hb : b < (occFrom i W t).length), k ≠ 0 →
        rel op (un * (occFrom i W t)[b] + ud * (C - (k + b))) (un + M)) ∧
      (∀ a b (hab : a < b) (hb : b < (occFrom i W t).length),
        rel op (un * (occFrom i W t)[b] + ud * (C - (k + b)))
          (un + (un * (occFrom i W t)[a] + ud * (C - (k + a))))) := by
  intro W
  induction W with
  | nil =>
    intro t k M _
    refine ⟨rfl, ?_, ?_⟩
    · intro b hb; simp [occFrom] at hb
    · intro a b _ hb; simp [occFrom] at hb
  | cons x W ih =>
    intro t k M hne
    cases hx : Nat.beq x i
    · have e : scanW i un ud C op fin0 (x :: W) t k M = scanW i un ud C op fin0 W (t + 1) k M := by
        simp [scanW, hx]
      have eo : occFrom i (x :: W) t = occFrom i W (t + 1) := by simp [occFrom_cons, hx]
      rw [e] at hne ⊢
      simp only [eo]
      exact ih (t + 1) k M hne
    · cases hg : gapOK un ud C op t k M
      · exfalso; apply hne; simp [scanW, hx, hg]
      · have e : scanW i un ud C op fin0 (x :: W) t k M =
            scanW i un ud C op fin0 W (t + 1) (k + 1) (gapMin un ud C t k M) := by
          simp [scanW, hx, hg]
        have eo : occFrom i (x :: W) t = t :: occFrom i W (t + 1) := by simp [occFrom_cons, hx]
        rw [e] at hne ⊢
        simp only [eo]
        obtain ⟨h1, h2, h3⟩ := ih (t + 1) (k + 1) (gapMin un ud C t k M) hne
        set Q := occFrom i W (t + 1) with hQ
        have hM : gapMin un ud C t k M ≤ un * t + ud * (C - k) := gapMin_le_h _ _ _ _ _ _
        refine ⟨?_, ?_, ?_⟩
        · rw [h1]; simp; ring
        · intro b hb hk
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, add_zero]
            exact gapOK_rel hg hk
          | succ b =>
            simp only [List.getElem_cons_succ]
            have hb' : b < Q.length := by simpa using hb
            have := h2 b hb' (by omega)
            have e2 : k + (b + 1) = k + 1 + b := by ring
            rw [e2]
            exact rel_mono this (by have := gapMin_le_M (un := un) (ud := ud) (C := C) (t := t) (M := M) hk; omega)
        · intro a b hab hb
          cases b with
          | zero => omega
          | succ b =>
            have hb' : b < Q.length := by simpa using hb
            simp only [List.getElem_cons_succ]
            have e2 : k + (b + 1) = k + 1 + b := by ring
            rw [e2]
            cases a with
            | zero =>
              simp only [List.getElem_cons_zero, add_zero]
              have := h2 b hb' (by omega)
              exact rel_mono this (by omega)
            | succ a =>
              simp only [List.getElem_cons_succ]
              have e3 : k + (a + 1) = k + 1 + a := by ring
              rw [e3]
              exact h3 a b (by omega) hb'

theorem occurrences_cons (a : ℕ) (w : List ℕ) (i : ℕ) :
    occurrences (a :: w) i = (if a = i then [0] else []) ++ (occurrences w i).map (· + 1) := by
  unfold occurrences
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have e1 : ((a :: w)[0]? == some i) = decide (a = i) := by
    by_cases h : a = i <;> simp [h]
  rw [e1]
  have e2 : ((fun t => (a :: w)[t]? == some i) ∘ Nat.succ) = fun t => w[t]? == some i := by
    funext t; simp
  rw [e2]
  by_cases h : a = i <;> simp [h]

theorem occFrom_eq (i : ℕ) : ∀ (w : List ℕ) (t : ℕ), occFrom i w t = (occurrences w i).map (· + t) := by
  intro w
  induction w with
  | nil => intro t; simp [occFrom, occurrences]
  | cons a w ih =>
    intro t
    rw [occFrom_cons, occurrences_cons, ih]
    by_cases h : a = i
    · have : Nat.beq a i = true := by simp [h]
      rw [this]; simp [h, List.map_map, Function.comp_def, Nat.add_comm, Nat.add_left_comm]
    · have : Nat.beq a i = false := by
        cases hb : Nat.beq a i
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      rw [this]; simp [h, List.map_map, Function.comp_def, Nat.add_comm, Nat.add_left_comm]

theorem occFrom_append (i : ℕ) : ∀ (w w' : List ℕ) (t : ℕ),
    occFrom i (w ++ w') t = occFrom i w t ++ occFrom i w' (t + w.length) := by
  intro w
  induction w with
  | nil => intro w' t; simp [occFrom]
  | cons a w ih =>
    intro w' t
    rw [List.cons_append, occFrom_cons, occFrom_cons, ih]
    have e : t + 1 + w.length = t + (a :: w).length := by simp; ring
    rw [e]
    cases Nat.beq a i <;> rfl

theorem lenC_eq (rest : ℕ → ℕ) : ∀ f c t, lenC rest f c t = rest (t + (decodeChunk f c).length) := by
  intro f
  induction f with
  | zero => intro c t; rfl
  | succ f ih =>
    intro c t
    show cond (Nat.blt c 16) (rest t) (lenC rest f (Nat.div c 16) (Nat.add t 1)) = _
    simp only [decodeChunk]
    cases Nat.blt c 16
    · simp only [cond_false, List.length_cons]
      have e2 : Nat.div c 16 = c / 16 := rfl
      rw [ih, e2]; congr 1; show t + 1 + _ = _; ring
    · rfl

theorem wlen_eq (cs : List ℕ) : wlen cs = (decodeWord cs).length := by
  have : ∀ t, List.rec (motive := fun _ => ℕ → ℕ) (fun t => t) (fun c _ ih t => lenC ih 64 c t) cs t =
      t + (decodeWord cs).length := by
    induction cs with
    | nil => intro t; rfl
    | cons c cs ih =>
      intro t
      show lenC _ 64 c t = _
      rw [lenC_eq, ih]
      simp only [decodeWord, List.length_append]; ring
  show List.rec (motive := fun _ => ℕ → ℕ) (fun t => t) (fun c _ ih t => lenC ih 64 c t) cs 0 = _
  rw [this 0, zero_add]

theorem tasksOK_get (cs : List ℕ) (N : ℕ) :
    ∀ (bs : List QB) (i0 : ℕ), tasksOK cs N bs i0 = true →
      ∀ j (hj : j < bs.length), taskOK cs N (i0 + j) bs[j] = true := by
  intro bs
  induction bs with
  | nil => intro i0 _ j hj; simp at hj
  | cons b bs ih =>
    intro i0 h j hj
    have h' : taskOK cs N i0 b = true ∧ tasksOK cs N bs (Nat.add i0 1) = true := by
      have : tasksOK cs N (b :: bs) i0 = (taskOK cs N i0 b && tasksOK cs N bs (Nat.add i0 1)) := rfl
      rw [this] at h; simpa using h
    cases j with
    | zero => simpa using h'.1
    | succ j =>
      have := ih (i0 + 1) h'.2 j (by simpa using hj)
      simp only [List.getElem_cons_succ]
      rw [show i0 + (j + 1) = i0 + 1 + j by ring]
      exact this

/-- What a passing task check gives about the extended occurrences. -/
theorem taskOK_spec (cs : List ℕ) (i : ℕ) (b : QB)
    (h : taskOK cs (decodeWord cs).length i b = true) :
    0 < b.num ∧ 0 < b.den ∧ 1 ≤ (occurrences (decodeWord cs) i).length ∧
      (decodeWord cs).length * b.num ≤ (occurrences (decodeWord cs) i).length * b.den ∧
      ∀ j k, j < k → k < 2 * (occurrences (decodeWord cs) i).length →
        rel b.strict
          (b.num * extOcc (decodeWord cs) i k + b.den * (2 * (decodeWord cs).length - k))
          (b.num + (b.num * extOcc (decodeWord cs) i j + b.den * (2 * (decodeWord cs).length - j))) := by
  set w := decodeWord cs with hw
  set N := w.length with hN
  set P := occurrences w i with hP
  unfold taskOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨hnum, hden⟩, hr, hmean⟩ := h
  rw [scan2_eq] at hr hmean
  set r := scanW i b.num b.den (Nat.mul 2 N) b.strict fin0 (w ++ w) 0 0 0 with hrdef
  have hr0 : r ≠ 0 := by omega
  obtain ⟨h1, -, h3⟩ := scanW_inv i b.num b.den (Nat.mul 2 N) b.strict (w ++ w) 0 0 0 hr0
  have hQ : occFrom i (w ++ w) 0 = P ++ P.map (· + N) := by
    rw [occFrom_append, occFrom_eq, occFrom_eq]; simp [hP, hN]
  simp only [hQ] at h1 h3
  simp only [List.length_append, List.length_map, zero_add] at h1
  have hlen : (P ++ P.map (· + N)).length = 2 * P.length := by simp; ring
  refine ⟨hnum, hden, by omega, ?_, ?_⟩
  · have : Nat.mul (Nat.mul 2 N) b.num ≤ Nat.mul (Nat.sub r 1) b.den := hmean
    have e : Nat.sub r 1 = 2 * P.length := by
      rw [hrdef, h1]; show P.length + P.length + 1 - 1 = _; omega
    rw [e] at this
    simp only [Nat.mul_eq] at this
    nlinarith
  · intro j k hjk hk
    have hk' : k < (P ++ P.map (· + N)).length := by rw [hlen]; exact hk
    have := h3 j k hjk hk'
    have ext : ∀ m (hm : m < (P ++ P.map (· + N)).length), (P ++ P.map (· + N))[m] = extOcc w i m := by
      intro m hm
      unfold extOcc
      simp only
      rw [List.getElem_append]
      by_cases hm' : m < P.length
      · rw [dif_pos hm', if_pos hm', List.getD_eq_getElem _ _ hm']
      · rw [dif_neg hm', if_neg hm']
        simp only [List.getElem_map]
        have hmP : m - P.length < P.length := by
          simp at hm; omega
        rw [List.getD_eq_getElem _ _ hmP]
    rw [ext k hk', ext j (by omega)] at this
    simpa [zero_add, Nat.mul_eq] using this

theorem gapTest_of (w : List ℕ) (i p q : ℕ) (hn : 1 ≤ (occurrences w i).length)
    (hm : w.length * q ≤ (occurrences w i).length * p)
    (H : ∀ j k, j < k → k < 2 * (occurrences w i).length →
      (((extOcc w i k : ℤ) - (extOcc w i j : ℤ) - 1) * (q : ℤ)) < (((k : ℤ) - (j : ℤ)) * (p : ℤ))) :
    gapTest w i p q = true := by
  unfold gapTest
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨hn, hm⟩, fun k hk j hj => H j k hj hk⟩

theorem occ_len_le (w : List ℕ) (i : ℕ) : (occurrences w i).length ≤ w.length := by
  unfold occurrences
  exact (List.length_filter_le _ _).trans (by simp)

theorem task_serves (cs : List ℕ) (i : ℕ) (b : QB) (x : ℚ)
    (h : taskOK cs (decodeWord cs).length i b = true) (hx : 0 < x) (hup : QB.Up b x) :
    Serves (sch (decodeWord cs)) i (1 / x) := by
  obtain ⟨hnum, hden, hn, hmean, H⟩ := taskOK_spec cs i b h
  set w := decodeWord cs with hw
  set N := w.length with hN
  set n := (occurrences w i).length with hn'
  have hnN : n ≤ N := occ_len_le w i
  -- integer form of the gap condition
  have Hz : ∀ j k, j < k → k < 2 * n →
      (if b.strict then
        ((extOcc w i k : ℤ) - extOcc w i j - 1) * (b.num : ℤ) ≤ ((k : ℤ) - j) * b.den
      else ((extOcc w i k : ℤ) - extOcc w i j - 1) * (b.num : ℤ) < ((k : ℤ) - j) * b.den) := by
    intro j k hjk hk
    have := H j k hjk hk
    unfold rel at this
    have hkN : k ≤ 2 * N := by omega
    have hjN : j ≤ 2 * N := by omega
    cases hs : b.strict
    · simp only [hs, if_false, Bool.false_eq_true] at this ⊢
      have := (Int.ofNat_lt.mpr this)
      push_cast [Nat.cast_sub hkN, Nat.cast_sub hjN] at this
      nlinarith
    · simp only [hs, if_true] at this ⊢
      have := (Int.ofNat_le.mpr this)
      push_cast [Nat.cast_sub hkN, Nat.cast_sub hjN] at this
      nlinarith
  have hnumQ : (0 : ℚ) < b.num := by exact_mod_cast hnum
  have hdenQ : (0 : ℚ) < b.den := by exact_mod_cast hden
  unfold QB.Up at hup
  cases hs : b.strict
  · simp only [hs, if_false, Bool.false_eq_true] at hup Hz
    have hg : gapTest w i b.den b.num = true :=
      gapTest_of w i b.den b.num hn hmean Hz
    have hsv : Serves (sch w) i ((b.den : ℚ) / b.num) := fun t W => serves_of_gap w i b.den b.num hnum hg t W
    refine serves_mono (by positivity) ?_ hsv
    rw [div_le_div_iff₀ hnumQ hx]
    rw [le_div_iff₀ hdenQ] at hup
    linarith
  · simp only [hs, if_true] at hup Hz
    set a : ℚ := 1 / x with ha
    have hapos : 0 < a := by positivity
    have hlt : (b.den : ℚ) / b.num < a := by
      rw [ha, div_lt_div_iff₀ hnumQ hx]
      rw [lt_div_iff₀ hdenQ] at hup
      linarith
    have hanum : 0 < a.num := Rat.num_pos.mpr hapos
    set p' := a.num.toNat with hp'
    set q' := a.den with hq'
    have hp'z : (p' : ℤ) = a.num := Int.toNat_of_nonneg hanum.le
    have hq'pos : 0 < q' := a.den_pos
    have ha' : a = (p' : ℚ) / q' := by
      rw [hp', hq']
      have : ((a.num.toNat : ℕ) : ℚ) = (a.num : ℚ) := by exact_mod_cast hp'z
      rw [this, Rat.num_div_den]
    -- den * q' < p' * num
    have hcross : (b.den : ℤ) * q' < (p' : ℤ) * b.num := by
      have h1 : (b.den : ℚ) / b.num < (p' : ℚ) / q' := ha' ▸ hlt
      have hq'Q : (0 : ℚ) < q' := by exact_mod_cast hq'pos
      rw [div_lt_div_iff₀ hnumQ hq'Q] at h1
      exact_mod_cast h1
    have hg : gapTest w i p' q' = true := by
      apply gapTest_of w i p' q' hn
      · have h1 : (N : ℤ) * b.num ≤ (n : ℤ) * b.den := by exact_mod_cast hmean
        have h2 : ((N * q' : ℕ) : ℤ) ≤ ((n * p' : ℕ) : ℤ) := by
          push_cast
          have hnum' : (0 : ℤ) < b.num := by exact_mod_cast hnum
          have hNn : (0 : ℤ) ≤ N := by positivity
          have hnn : (0 : ℤ) ≤ n := by positivity
          by_contra hc
          push Not at hc
          nlinarith
        exact_mod_cast h2
      · intro j k hjk hk
        have := Hz j k hjk hk
        have hnum' : (0 : ℤ) < b.num := by exact_mod_cast hnum
        have hkj : (0 : ℤ) < (k : ℤ) - j := by omega
        have hq'z : (0 : ℤ) < q' := by exact_mod_cast hq'pos
        set g : ℤ := (extOcc w i k : ℤ) - extOcc w i j - 1
        by_cases hg0 : g ≤ 0
        · have : 0 < ((k : ℤ) - j) * p' := by
            have : (0 : ℤ) < p' := by
              have := hcross; have : (0:ℤ) ≤ b.den * q' := by positivity
              nlinarith
            positivity
          nlinarith
        · push Not at hg0
          by_contra hc
          push Not at hc
          nlinarith
    have hsv : Serves (sch w) i ((p' : ℚ) / q') := fun t W => serves_of_gap w i p' q' hq'pos hg t W
    rw [← ha'] at hsv
    exact hsv

/-- **Word soundness**: a word passing `wordOK` schedules every positive density vector in its box. -/
theorem wordOK_sound (cs : List ℕ) (bs : List QB) (h : wordOK cs bs = true) (d : List ℚ)
    (hd : InBox bs d) (hpos : ∀ x ∈ d, 0 < x) : RatSchedulable (d.map fun x => 1 / x) := by
  unfold wordOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨-, h⟩ := h
  rw [wlen_eq] at h
  have hlen : bs.length = d.length := hd.length_eq
  refine ⟨?_, sch (decodeWord cs), ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    have := hpos x hx
    positivity
  · intro i hi
    simp only [List.length_map] at hi
    have hib : i < bs.length := by omega
    have ht := tasksOK_get cs _ bs 0 h i hib
    rw [zero_add] at ht
    simp only [List.getElem_map]
    exact task_serves cs i bs[i] d[i] ht (hpos _ (List.getElem_mem _))
      (List.forall₂_iff_get.1 hd |>.2 i hib (by omega))

end PinwheelDensity.ExactRange.Cover.WS
end

-- ===== Solutions/Lib/TreeSound.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.TS

open PinwheelDensity.ExactRange.Cover

/-- Value of a bound. -/
def val (b : QB) : ℚ := (b.num : ℚ) / b.den

theorem frc_eq {α : Sort _} (x : ℕ) (k : ℕ → α) : frc x k = k x := by
  cases x <;> rfl

theorem frcB_eq {α : Sort _} (x : Bool) (k : Bool → α) : frcB x k = k x := by
  cases x <;> rfl

theorem frcQ_eq {α : Sort _} (b : QB) (k : QB → α) : frcQ b k = k b := by
  unfold frcQ; simp only [frc_eq, frcB_eq]

theorem frcL_eq {α : Sort _} (l : List QB) (k : List QB → α) : frcL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih =>
    show frcQ a (fun a' => frcL t fun t' => k (a' :: t')) = _
    rw [frcQ_eq, ih]

theorem qlt_iff {an ad bn bd : ℕ} (ha : 0 < ad) (hb : 0 < bd) :
    qlt an ad bn bd = true ↔ (an : ℚ) / ad < (bn : ℚ) / bd := by
  unfold qlt
  have ha' : (0 : ℚ) < ad := by exact_mod_cast ha
  have hb' : (0 : ℚ) < bd := by exact_mod_cast hb
  rw [div_lt_div_iff₀ ha' hb', Nat.blt_eq]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem qle_iff {an ad bn bd : ℕ} (ha : 0 < ad) (hb : 0 < bd) :
    qle an ad bn bd = true ↔ (an : ℚ) / ad ≤ (bn : ℚ) / bd := by
  unfold qle
  have ha' : (0 : ℚ) < ad := by exact_mod_cast ha
  have hb' : (0 : ℚ) < bd := by exact_mod_cast hb
  rw [div_le_div_iff₀ ha' hb', Nat.ble_eq]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem qlt_false {an ad bn bd : ℕ} (ha : 0 < ad) (hb : 0 < bd) :
    qlt an ad bn bd = false ↔ (bn : ℚ) / bd ≤ (an : ℚ) / ad := by
  rw [← not_lt, ← qlt_iff ha hb]; simp

theorem Lo_iff (b : QB) (x : ℚ) : QB.Lo b x ↔ (if b.strict then val b < x else val b ≤ x) := by
  unfold QB.Lo val; rfl

theorem Up_iff (b : QB) (x : ℚ) : QB.Up b x ↔ (if b.strict then x < val b else x ≤ val b) := by
  unfold QB.Up val; rfl

theorem Lo_le {b : QB} {x : ℚ} (h : QB.Lo b x) : val b ≤ x := by
  rw [Lo_iff] at h; split_ifs at h <;> linarith

theorem Up_le {b : QB} {x : ℚ} (h : QB.Up b x) : x ≤ val b := by
  rw [Up_iff] at h; split_ifs at h <;> linarith

theorem Lo_mono {b : QB} {x y : ℚ} (h : QB.Lo b x) (hxy : x ≤ y) : QB.Lo b y := by
  rw [Lo_iff] at *; split_ifs at * <;> linarith

theorem Up_mono {b : QB} {x y : ℚ} (h : QB.Up b x) (hxy : y ≤ x) : QB.Up b y := by
  rw [Up_iff] at *; split_ifs at * <;> linarith

/-- Positive denominator. -/
def PD (b : QB) : Prop := 0 < b.den

theorem loMax_den {a b : QB} (ha : PD a) (hb : PD b) : PD (loMax a b) := by
  unfold loMax PD at *
  cases qlt a.num a.den b.num b.den <;> cases qlt b.num b.den a.num a.den <;> simpa

theorem upMin_den {a b : QB} (ha : PD a) (hb : PD b) : PD (upMin a b) := by
  unfold upMin PD at *
  cases qlt a.num a.den b.num b.den <;> cases qlt b.num b.den a.num a.den <;> simpa

theorem loMax_Lo {a b : QB} (ha : PD a) (hb : PD b) {x : ℚ} (h1 : QB.Lo a x) (h2 : QB.Lo b x) :
    QB.Lo (loMax a b) x := by
  unfold loMax
  cases h : qlt a.num a.den b.num b.den
  · cases h' : qlt b.num b.den a.num a.den
    · simp only [cond_false]
      rw [qlt_false ha hb] at h
      rw [qlt_false hb ha] at h'
      unfold QB.Lo at h1 h2 ⊢
      cases hsa : a.strict <;> cases hsb : b.strict <;> simp_all <;> linarith
    · simpa using h1
  · simpa using h2

theorem upMin_Up {a b : QB} (ha : PD a) (hb : PD b) {x : ℚ} (h1 : QB.Up a x) (h2 : QB.Up b x) :
    QB.Up (upMin a b) x := by
  unfold upMin
  cases h : qlt a.num a.den b.num b.den
  · cases h' : qlt b.num b.den a.num a.den
    · simp only [cond_false]
      rw [qlt_false ha hb] at h
      rw [qlt_false hb ha] at h'
      unfold QB.Up at h1 h2 ⊢
      cases hsa : a.strict <;> cases hsb : b.strict <;> simp_all <;> linarith
    · simpa using h2
  · simpa using h1

/-! ### Normalization -/

theorem normLo_cons (a : QB) (l : List QB) :
    normLo (a :: l) = List.casesOn (motive := fun _ => List QB) (normLo l) [a]
      (fun b t => loMax a b :: b :: t) := rfl

theorem normLo_length (l : List QB) : (normLo l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [normLo_cons]
    rcases h : normLo t with _ | ⟨b, t'⟩
    · rw [h] at ih; simp at ih; simp [ih]
    · rw [h] at ih; simp at ih ⊢; omega

theorem normLo_den (l : List QB) (h : ∀ b ∈ l, PD b) : ∀ b ∈ normLo l, PD b := by
  induction l with
  | nil => simp [normLo]
  | cons a t ih =>
    rw [normLo_cons]
    have ha := h a (by simp)
    have ih' := ih (fun b hb => h b (by simp [hb]))
    rcases hn : normLo t with _ | ⟨b, t'⟩
    · simpa using ha
    · rw [hn] at ih'
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact loMax_den ha (ih' _ (by simp))
      · exact ih' _ (by simp)
      · exact ih' _ (by simp [hc])

theorem normLo_sound (l : List QB) (hl : ∀ b ∈ l, PD b) :
    ∀ d : List ℚ, d.Pairwise (· ≥ ·) → List.Forall₂ QB.Lo l d → List.Forall₂ QB.Lo (normLo l) d := by
  induction l with
  | nil => intro d _ h; simpa [normLo] using h
  | cons a t ih =>
    intro d hd h
    rcases h with _ | ⟨hax, ht⟩
    rename_i x d'
    rw [List.pairwise_cons] at hd
    have ih' := ih (fun b hb => hl b (by simp [hb])) d' hd.2 ht
    rw [normLo_cons]
    rcases hn : normLo t with _ | ⟨b, t'⟩
    · rw [hn] at ih'
      exact List.Forall₂.cons hax ih'
    · rw [hn] at ih'
      rcases ih' with _ | ⟨hby, ht'⟩
      rename_i y d''
      have hxy : y ≤ x := hd.1 y (by simp)
      have hbden : PD b := normLo_den t (fun b hb => hl b (by simp [hb])) b (by rw [hn]; simp)
      exact List.Forall₂.cons (loMax_Lo (hl a (by simp)) hbden hax (Lo_mono hby hxy))
        (List.Forall₂.cons hby ht')

theorem normUpAux_cons (a : QB) (l : List QB) (c : QB) :
    normUpAux (a :: l) c = upMin c a :: normUpAux l (upMin c a) := rfl

theorem normUpAux_length (l : List QB) : ∀ c, (normUpAux l c).length = l.length := by
  induction l with
  | nil => intro c; rfl
  | cons a t ih => intro c; rw [normUpAux_cons]; simp [ih]

theorem normUp_length (l : List QB) : (normUp l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a t => show (a :: normUpAux t a).length = _; simp [normUpAux_length]

theorem normUpAux_den (l : List QB) (hl : ∀ b ∈ l, PD b) : ∀ c, PD c → ∀ b ∈ normUpAux l c, PD b := by
  induction l with
  | nil => intro c _ b hb; simp [normUpAux] at hb
  | cons a t ih =>
    intro c hc b hb
    rw [normUpAux_cons] at hb
    have hm : PD (upMin c a) := upMin_den hc (hl a (by simp))
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hm
    · exact ih (fun b hb => hl b (by simp [hb])) _ hm b hb

theorem normUp_den (l : List QB) (hl : ∀ b ∈ l, PD b) : ∀ b ∈ normUp l, PD b := by
  cases l with
  | nil => intro b hb; simp [normUp] at hb
  | cons a t =>
    intro b hb
    change b ∈ a :: normUpAux t a at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hl b (by simp)
    · exact normUpAux_den t (fun b hb => hl b (by simp [hb])) a (hl a (by simp)) b hb

theorem normUpAux_sound (l : List QB) (hl : ∀ b ∈ l, PD b) :
    ∀ (c : QB) (d : List ℚ), PD c → d.Pairwise (· ≥ ·) → (∀ y ∈ d, QB.Up c y) →
      List.Forall₂ QB.Up l d → List.Forall₂ QB.Up (normUpAux l c) d := by
  induction l with
  | nil => intro c d _ _ _ h; simpa [normUpAux] using h
  | cons a t ih =>
    intro c d hc hd hcd h
    rcases h with _ | ⟨hay, ht⟩
    rename_i y d'
    rw [List.pairwise_cons] at hd
    rw [normUpAux_cons]
    have hm : PD (upMin c a) := upMin_den hc (hl a (by simp))
    have hmy : QB.Up (upMin c a) y := upMin_Up hc (hl a (by simp)) (hcd y (by simp)) hay
    refine List.Forall₂.cons hmy ?_
    exact ih (fun b hb => hl b (by simp [hb])) _ d' hm hd.2
      (fun z hz => Up_mono hmy (hd.1 z hz)) ht

theorem normUp_sound (l : List QB) (hl : ∀ b ∈ l, PD b) :
    ∀ d : List ℚ, d.Pairwise (· ≥ ·) → List.Forall₂ QB.Up l d → List.Forall₂ QB.Up (normUp l) d := by
  intro d hd h
  cases l with
  | nil => simpa [normUp] using h
  | cons a t =>
    change List.Forall₂ QB.Up (a :: normUpAux t a) d
    rcases h with _ | ⟨hay, ht⟩
    rename_i y d'
    rw [List.pairwise_cons] at hd
    exact List.Forall₂.cons hay (normUpAux_sound t (fun b hb => hl b (by simp [hb])) a d'
      (hl a (by simp)) hd.2 (fun z hz => Up_mono hay (hd.1 z hz)) ht)

/-! ### List helpers -/

theorem nthD_eq {β : Type} (l : List β) (x : β) : ∀ j, nthD l x j = l.getD j x := by
  induction l with
  | nil => intro j; rfl
  | cons a t ih =>
    intro j
    cases j with
    | zero => rfl
    | succ j => show nthD t x j = _; rw [ih]; rfl

theorem lenR_eq {β : Type} (l : List β) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => show Nat.add (lenR t) 1 = _; rw [ih]; rfl

theorem takeR_eq {β : Type} : ∀ (k : ℕ) (l : List β), takeR k l = l.take k := by
  intro k
  induction k with
  | zero => intro l; rfl
  | succ k ih =>
    intro l
    cases l with
    | nil => rfl
    | cons a t => show a :: takeR k t = _; rw [ih]; rfl

theorem setR_eq {β : Type} (l : List β) (v : β) : ∀ j, setR l v j = l.set j v := by
  induction l with
  | nil => intro j; rfl
  | cons a t ih =>
    intro j
    cases j with
    | zero => rfl
    | succ j => show a :: setR t v j = _; rw [ih]; rfl

theorem fstL_eq (R : Region) : fstL R = R.map Prod.fst := by
  induction R with
  | nil => rfl
  | cons p t ih => show p.1 :: fstL t = _; rw [ih]; rfl

theorem sndL_eq (R : Region) : sndL R = R.map Prod.snd := by
  induction R with
  | nil => rfl
  | cons p t ih => show p.2 :: sndL t = _; rw [ih]; rfl

theorem regionOK_spec (R : Region) (h : regionOK R = true) : ∀ p ∈ R, PD p.1 ∧ PD p.2 := by
  induction R with
  | nil => simp
  | cons q t ih =>
    have h' : (Nat.blt 0 q.1.den && Nat.blt 0 q.2.den && regionOK t) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨h'.1.1, h'.1.2⟩
    · exact ih h'.2 p hp

theorem nStrict_cons (a : QB) (l : List QB) :
    nStrict (a :: l) = cond a.strict (nStrict l + 1) (nStrict l) := rfl

theorem qsumD_pos (l : List QB) (h : ∀ b ∈ l, PD b) : 0 < qsumD l := by
  induction l with
  | nil => show 0 < 1; omega
  | cons a t ih =>
    show 0 < Nat.mul a.den (qsumD t)
    exact Nat.mul_pos (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem qsumP_snd (l : List QB) : (qsumP l).2 = qsumD l := by
  induction l with
  | nil => rfl
  | cons a t ih => show Nat.mul a.den (qsumP t).2 = Nat.mul a.den (qsumD t); rw [ih]

theorem qsumN_cons (a : QB) (t : List QB) :
    qsumN (a :: t) = a.num * qsumD t + qsumN t * a.den := by
  show Nat.add (Nat.mul a.num (qsumP t).2) (Nat.mul (qsumP t).1 a.den) = _
  rw [qsumP_snd]; rfl

theorem qsumD_cons (a : QB) (t : List QB) : qsumD (a :: t) = a.den * qsumD t := rfl

theorem qsum_val (l : List QB) (h : ∀ b ∈ l, PD b) :
    (qsumN l : ℚ) / qsumD l = (l.map val).sum := by
  induction l with
  | nil => simp [qsumN, qsumD, qsumP]
  | cons a t ih =>
    have ih' := ih (fun b hb => h b (by simp [hb]))
    have hpos := qsumD_pos t (fun b hb => h b (by simp [hb]))
    have ha : (0 : ℚ) < a.den := by exact_mod_cast (h a (by simp))
    have hq : (0 : ℚ) < qsumD t := by exact_mod_cast hpos
    rw [qsumN_cons, qsumD_cons, List.map_cons, List.sum_cons, ← ih']
    push_cast
    unfold val
    field_simp

/-- Sum of lower bounds. -/
theorem sum_lo (S : List QB) (x : List ℚ) (h : List.Forall₂ QB.Lo S x) :
    (S.map val).sum ≤ x.sum ∧ (0 < nStrict S → (S.map val).sum < x.sum) := by
  induction h with
  | nil => simp [nStrict]
  | @cons a y S' x' hax _ ih =>
    simp only [List.map_cons, List.sum_cons, nStrict_cons]
    have hle := Lo_le hax
    refine ⟨by linarith [ih.1], ?_⟩
    intro hs
    cases hsa : a.strict
    · simp only [hsa, cond_false] at hs
      linarith [ih.2 hs]
    · rw [Lo_iff, hsa] at hax
      simp only [if_true] at hax
      linarith [ih.1]

theorem sum_lo_drop (S : List QB) (x : List ℚ) (h : List.Forall₂ QB.Lo S x) :
    ∀ j (hj : j < S.length) (hjx : j < x.length),
      (S.map val).sum - val S[j] ≤ x.sum - x[j] ∧
      (0 < nStrict S - cond S[j].strict 1 0 → (S.map val).sum - val S[j] < x.sum - x[j]) := by
  induction h with
  | nil => intro j hj; simp at hj
  | @cons a y S' x' hax hrest ih =>
    intro j hj hjx
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.map_cons, List.sum_cons, nStrict_cons]
      have := sum_lo S' x' hrest
      refine ⟨by linarith [this.1], ?_⟩
      intro hs
      cases hsa : a.strict <;> simp only [hsa, cond_false, cond_true] at hs <;>
        [linarith [this.2 (by omega)]; linarith [this.2 (by omega)]]
    | succ j =>
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons, nStrict_cons]
      have hj' : j < S'.length := by simpa using hj
      have hjx' : j < x'.length := by simpa using hjx
      have ih' := ih j hj' hjx'
      have hle := Lo_le hax
      refine ⟨by linarith [ih'.1], ?_⟩
      intro hs
      cases hsa : a.strict
      · simp only [hsa, cond_false] at hs
        linarith [ih'.2 hs]
      · rw [Lo_iff, hsa] at hax
        simp only [if_true] at hax
        linarith [ih'.1]

/-! ### Certifying box bounds -/

theorem upFits_sound {h u : QB} (hh : PD h) (hu : PD u) (hf : upFits h u = true) {x : ℚ}
    (hx : QB.Up h x) : QB.Up u x := by
  unfold upFits at hf
  rw [Up_iff] at hx ⊢
  have e1 : ∀ b : QB, val b = (b.num : ℚ) / b.den := fun _ => rfl
  cases hus : u.strict
  · simp only [hus, cond_false] at hf
    rw [qle_iff hh hu] at hf
    simp only [Bool.false_eq_true, if_false]
    rw [e1 u]
    split_ifs at hx <;> rw [e1 h] at hx <;> linarith
  · simp only [hus, cond_true, Bool.or_eq_true, Bool.and_eq_true] at hf
    simp only [if_true]
    rw [e1 u]
    rcases hf with hf | ⟨hs, hf⟩
    · rw [qlt_iff hh hu] at hf
      split_ifs at hx <;> rw [e1 h] at hx <;> linarith
    · rw [qle_iff hh hu] at hf
      rw [hs, if_pos rfl, e1 h] at hx
      linarith

theorem sumFits_sound {Bn Bd Tn Td : ℕ} {l u : QB} {s : Bool} (hBd : 0 < Bd) (hTd : 0 < Td)
    (hl : PD l) (hu : PD u) (h : sumFits Bn Bd Tn Td l s u = true) (x : ℚ)
    (hx : x ≤ (Bn : ℚ) / Bd - (Tn : ℚ) / Td + val l)
    (hxs : s = true → x < (Bn : ℚ) / Bd - (Tn : ℚ) / Td + val l) : QB.Up u x := by
  unfold sumFits at h
  have hd1 : 0 < Nat.mul Bd l.den := Nat.mul_pos hBd hl
  have hd2 : 0 < Nat.mul u.den Td := Nat.mul_pos hu hTd
  have hBdQ : (0 : ℚ) < Bd := by exact_mod_cast hBd
  have hTdQ : (0 : ℚ) < Td := by exact_mod_cast hTd
  have hlQ : (0 : ℚ) < l.den := by exact_mod_cast hl
  have huQ : (0 : ℚ) < u.den := by exact_mod_cast hu
  have eL : ((Nat.add (Nat.mul Bn l.den) (Nat.mul l.num Bd) : ℕ) : ℚ) / ((Nat.mul Bd l.den : ℕ) : ℚ)
      = (Bn : ℚ) / Bd + val l := by
    unfold val; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; field_simp
  have eR : ((Nat.add (Nat.mul u.num Td) (Nat.mul Tn u.den) : ℕ) : ℚ) / ((Nat.mul u.den Td : ℕ) : ℚ)
      = val u + (Tn : ℚ) / Td := by
    unfold val; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; field_simp
  rw [Up_iff]
  cases hus : u.strict
  · simp only [hus, cond_false] at h
    rw [qle_iff hd1 hd2, eL, eR] at h
    simp only [Bool.false_eq_true, if_false]
    linarith
  · simp only [hus, cond_true, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [if_true]
    rcases h with h | ⟨hs, h⟩
    · rw [qlt_iff hd1 hd2, eL, eR] at h
      linarith
    · rw [qle_iff hd1 hd2, eL, eR] at h
      have := hxs hs
      linarith

theorem boxFits_spec (D : Dom) (lo : List QB) (nS Tn Td ns : ℕ) :
    ∀ (hi us : List QB) (i : ℕ), boxFits D lo nS Tn Td ns hi us i = true →
      us.length = hi.length ∧ ∀ p (hp : p < hi.length) (hq : p < us.length),
        upFits hi[p] us[p] = true ∨
          (starIdx D (i + p) < nS ∧
            sumFits D.Bn D.Bd Tn Td (nthD lo ⟨0, 1, false⟩ (starIdx D (i + p)))
              (Nat.blt 0 (Nat.sub ns (cond (nthD lo ⟨0, 1, false⟩ (starIdx D (i + p))).strict 1 0)))
              us[p] = true) := by
  intro hi
  induction hi with
  | nil =>
    intro us i h
    cases us with
    | nil => exact ⟨rfl, fun p hp => by simp at hp⟩
    | cons _ _ => exact absurd h (by simp [boxFits])
  | cons hd tl ih =>
    intro us i h
    cases us with
    | nil => exact absurd h (by simp [boxFits])
    | cons u us' =>
      have h' : ((upFits hd u ||
          (Nat.blt (starIdx D i) nS &&
            sumFits D.Bn D.Bd Tn Td (nthD lo ⟨0, 1, false⟩ (starIdx D i))
              (Nat.blt 0 (Nat.sub ns (cond (nthD lo ⟨0, 1, false⟩ (starIdx D i)).strict 1 0))) u)) &&
          boxFits D lo nS Tn Td ns tl us' (Nat.add i 1)) = true := h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h'
      obtain ⟨h1, h2⟩ := h'
      obtain ⟨hl, hp⟩ := ih us' (i + 1) h2
      refine ⟨by simp [hl], ?_⟩
      intro p hp1 hp2
      cases p with
      | zero =>
        simp only [List.getElem_cons_zero, add_zero]
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      | succ p =>
        simp only [List.getElem_cons_succ]
        have := hp p (by simpa using hp1) (by simpa using hp2)
        rw [show i + (p + 1) = i + 1 + p by ring]
        exact this

theorem crossed_spec : ∀ (lo hi : List QB), crossed lo hi = true →
    ∃ p, ∃ (h1 : p < lo.length) (h2 : p < hi.length),
      qlt hi[p].num hi[p].den lo[p].num lo[p].den = true ∨
        ((lo[p].strict || hi[p].strict) = true ∧ qle hi[p].num hi[p].den lo[p].num lo[p].den = true) := by
  intro lo
  induction lo with
  | nil => intro hi h; exact absurd h (by simp [crossed])
  | cons a t ih =>
    intro hi h
    cases hi with
    | nil => exact absurd h (by simp [crossed])
    | cons b bs =>
      have h' : (qlt b.num b.den a.num a.den ||
          ((a.strict || b.strict) && qle b.num b.den a.num a.den) || crossed t bs) = true := h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
      rcases h' with (h' | h') | h'
      · exact ⟨0, by simp, by simp, Or.inl h'⟩
      · exact ⟨0, by simp, by simp, Or.inr ⟨by simpa using h'.1, h'.2⟩⟩
      · obtain ⟨p, hp1, hp2, hp⟩ := ih bs h'
        exact ⟨p + 1, by simpa using hp1, by simpa using hp2, by simpa using hp⟩

/-! ### Leaves -/

/-- The summed part of a density vector. -/
def dSum (D : Dom) (d : List ℚ) : List ℚ := if D.pot then d.take (D.n - 1) else d

theorem setup (D : Dom) (R : Region) (hwf : regionWF D R = true) (d : List ℚ) (hm : D.Mem d)
    (hr : InRegion R d) :
    (∀ b ∈ normLo (fstL R), PD b) ∧ (∀ b ∈ normUp (sndL R), PD b) ∧
      List.Forall₂ QB.Lo (normLo (fstL R)) d ∧ List.Forall₂ QB.Up (normUp (sndL R)) d ∧
      0 < D.Bd ∧ d.length = D.n ∧ R.length = D.n ∧
      (∀ b ∈ summed D (normLo (fstL R)), PD b) ∧
      List.Forall₂ QB.Lo (summed D (normLo (fstL R))) (dSum D d) ∧
      (dSum D d).sum ≤ (D.Bn : ℚ) / D.Bd := by
  unfold regionWF at hwf
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hwf
  obtain ⟨⟨hok, hlen⟩, hBd⟩ := hwf
  rw [lenR_eq] at hlen
  have hpd := regionOK_spec R hok
  have hfst : ∀ b ∈ fstL R, PD b := by
    intro b hb; rw [fstL_eq] at hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb; exact (hpd p hp).1
  have hsnd : ∀ b ∈ sndL R, PD b := by
    intro b hb; rw [sndL_eq] at hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb; exact (hpd p hp).2
  have hlo0 : List.Forall₂ QB.Lo (fstL R) d := by
    rw [fstL_eq, List.forall₂_map_left_iff]; exact hr.imp fun _ _ h => h.1
  have hhi0 : List.Forall₂ QB.Up (sndL R) d := by
    rw [sndL_eq, List.forall₂_map_left_iff]; exact hr.imp fun _ _ h => h.2
  obtain ⟨hdl, hds, -, hsum⟩ := hm
  have hlo := normLo_sound _ hfst d hds hlo0
  have hlopd := normLo_den _ hfst
  refine ⟨hlopd, normUp_den _ hsnd, hlo, normUp_sound _ hsnd d hds hhi0, hBd, hdl, hlen, ?_, ?_, ?_⟩
  · intro b hb
    unfold summed at hb
    cases hp : D.pot <;> rw [hp] at hb <;> simp only [cond_false, cond_true] at hb
    · exact hlopd b hb
    · rw [takeR_eq] at hb; exact hlopd b (List.mem_of_mem_take hb)
  · unfold summed dSum
    cases hp : D.pot <;> simp only [cond_false, cond_true, if_false, if_true, Bool.false_eq_true]
    · exact hlo
    · rw [takeR_eq]; exact List.forall₂_take _ hlo
  · unfold dSum
    cases hp : D.pot <;> simp only [hp, if_false, if_true, Bool.false_eq_true] at hsum ⊢ <;> exact hsum

theorem starIdx_le (D : Dom) (p : ℕ) : starIdx D p ≤ p := by
  unfold starIdx
  cases D.pot <;> simp only [cond_false, cond_true, le_refl]
  cases h : Nat.ble p (Nat.sub D.n 2) <;> simp only [cond_false, cond_true, le_refl]
  have : ¬ p ≤ Nat.sub D.n 2 := by intro hle; rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
  show Nat.sub D.n 2 ≤ p
  omega

theorem summed_get (D : Dom) (lo : List QB) (j : ℕ) (hj : j < (summed D lo).length) :
    j < lo.length ∧ ∀ hj' : j < lo.length, (summed D lo)[j] = lo[j] := by
  revert hj
  rcases D with ⟨n, Bn, Bd, pot⟩
  cases pot
  · intro hj; exact ⟨hj, fun _ => rfl⟩
  · intro hj
    simp only [summed, cond_true, takeR_eq, List.length_take] at hj ⊢
    exact ⟨by omega, fun _ => by simp⟩

theorem dSum_get (D : Dom) (d : List ℚ) (j : ℕ) (hj : j < (dSum D d).length) :
    j < d.length ∧ ∀ hj' : j < d.length, (dSum D d)[j] = d[j] := by
  revert hj
  rcases D with ⟨n, Bn, Bd, pot⟩
  cases pot
  · intro hj; exact ⟨hj, fun _ => rfl⟩
  · intro hj
    simp only [dSum, if_true, List.length_take] at hj ⊢
    exact ⟨by omega, fun _ => by simp⟩

/-- **Leaf soundness**. -/
theorem leafOK_sound (D : Dom) (R : Region) (bx : List QB) (h : leafOK D R bx = true)
    (hbx : ∀ u ∈ bx, PD u) (d : List ℚ) (hm : D.Mem d) (hr : InRegion R d) : InBox bx d := by
  unfold leafOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hwf, h⟩ := h
  simp only [frcL_eq, frc_eq] at h
  obtain ⟨hlopd, hhipd, hlo, hhi, hBd, hdl, hRl, hSpd, hS, hsum⟩ := setup D R hwf d hm hr
  have hds := hm.2.1
  set lo := normLo (fstL R) with hlodef
  set hi := normUp (sndL R) with hhidef
  set S := summed D lo with hSdef
  obtain ⟨hlen, hspec⟩ := boxFits_spec D lo (lenR S) (qsumN S) (qsumD S) (nStrict S) hi bx 0 h
  have hhil : hi.length = d.length := hhi.length_eq
  have hlol : lo.length = d.length := hlo.length_eq
  have hTd := qsumD_pos S hSpd
  have hT := qsum_val S hSpd
  unfold InBox
  rw [List.forall₂_iff_get]
  refine ⟨by omega, ?_⟩
  intro p h1 h2
  simp only [List.get_eq_getElem]
  have hp := hspec p (by omega) h1
  rw [zero_add] at hp
  rcases hp with hp | ⟨hjS, hp⟩
  · exact upFits_sound (hhipd _ (List.getElem_mem _)) (hbx _ (List.getElem_mem _)) hp
      ((List.forall₂_iff_get.1 hhi).2 p (by omega) h2)
  · set j := starIdx D p with hj
    rw [lenR_eq] at hjS
    obtain ⟨hjlo, hSj⟩ := summed_get D lo j hjS
    have hjdS : j < (dSum D d).length := by rw [← hS.length_eq]; exact hjS
    obtain ⟨hjd, hdSj⟩ := dSum_get D d j hjdS
    rw [nthD_eq, List.getD_eq_getElem _ _ hjlo] at hp
    have hdrop := sum_lo_drop S (dSum D d) hS j hjS hjdS
    rw [hSj hjlo, hdSj hjd] at hdrop
    have hjp : d[p] ≤ d[j] := by
      rcases (starIdx_le D p).lt_or_eq with hlt | heq
      · exact List.pairwise_iff_getElem.1 hds j p hjd h2 hlt
      · simp only [← hj] at heq; simp [heq]
    have hUp := sumFits_sound hBd hTd (hlopd _ (List.getElem_mem _)) (hbx _ (List.getElem_mem _)) hp d[j]
      (by rw [hT]; linarith [hdrop.1])
      (by
        intro hs
        simp only [Nat.blt_eq] at hs
        have hs' : 0 < nStrict S - cond (S[j]'hjS).strict 1 0 := by
          rw [hSj hjlo]; exact hs
        have := hdrop.2 (by rw [hSj hjlo] at hs'; exact hs')
        rw [hT]; linarith)
    exact Up_mono hUp hjp

/-- **Emptiness soundness**. -/
theorem emptyTest_sound (D : Dom) (R : Region) (h : emptyTest D R = true) (d : List ℚ)
    (hm : D.Mem d) (hr : InRegion R d) : False := by
  unfold emptyTest at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hwf, h⟩ := h
  simp only [frcL_eq, frc_eq] at h
  obtain ⟨hlopd, hhipd, hlo, hhi, hBd, hdl, hRl, hSpd, hS, hsum⟩ := setup D R hwf d hm hr
  set lo := normLo (fstL R) with hlodef
  set hi := normUp (sndL R) with hhidef
  set S := summed D lo with hSdef
  have hTd := qsumD_pos S hSpd
  have hT := qsum_val S hSpd
  have hsl := sum_lo S (dSum D d) hS
  unfold emptyCore at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  have hBdQ : (0 : ℚ) < D.Bd := by exact_mod_cast hBd
  rcases h with (h | ⟨hns, h⟩) | h
  · rw [qlt_iff hBd hTd, hT] at h; linarith [hsl.1]
  · rw [qle_iff hBd hTd, hT] at h; linarith [hsl.2 hns]
  · obtain ⟨p, hp1, hp2, hp⟩ := crossed_spec lo hi h
    have hpd : p < d.length := by rw [← hlo.length_eq]; exact hp1
    have hL := (List.forall₂_iff_get.1 hlo).2 p hp1 hpd
    have hU := (List.forall₂_iff_get.1 hhi).2 p hp2 hpd
    simp only [List.get_eq_getElem] at hL hU
    have hlp := hlopd _ (List.getElem_mem hp1)
    have hhp := hhipd _ (List.getElem_mem hp2)
    rw [Lo_iff] at hL
    rw [Up_iff] at hU
    simp only [val] at hL hU
    rcases hp with hp | ⟨hs, hp⟩
    · rw [qlt_iff hhp hlp] at hp
      split_ifs at hL hU <;> linarith
    · rw [qle_iff hhp hlp] at hp
      simp only [Bool.or_eq_true] at hs
      rcases hs with hs | hs <;> simp only [hs, if_true] at hL hU <;> split_ifs at hL hU <;> linarith

/-! ### Trees -/

/-- A box all of whose (domain) points are good. -/
def BoxGood (S : List ℚ → Prop) (D : Dom) (bx : List QB) : Prop :=
  (∀ u ∈ bx, PD u) ∧ ∀ d, D.Mem d → InBox bx d → S (d.map fun x => 1 / x)

theorem InRegion_set (R : Region) (d : List ℚ) (hr : InRegion R d) (i : ℕ) (hi : i < R.length)
    (q : QB × QB) (hq : QB.Lo q.1 (d[i]'(by rw [← hr.length_eq]; exact hi)) ∧
      QB.Up q.2 (d[i]'(by rw [← hr.length_eq]; exact hi))) :
    InRegion (R.set i q) d := by
  unfold InRegion at *
  rw [List.forall₂_iff_get] at hr ⊢
  refine ⟨by simp [hr.1], ?_⟩
  intro j h1 h2
  simp only [List.get_eq_getElem] at hr ⊢
  by_cases hij : i = j
  · subst hij; simp only [List.getElem_set_self]; exact hq
  · rw [List.getElem_set_ne hij]
    exact hr.2 j (by simpa using h1) h2

theorem checkTree_sound (S : List ℚ → Prop) (D : Dom) (bt : BT) (holes : List Region)
    (hbox : ∀ k, BoxGood S D (btGet bt k)) (hholes : ∀ H ∈ holes, Covered S D H) :
    ∀ (T : CTree) (R : Region), checkTree D bt holes T R = true → Covered S D R := by
  intro T
  induction T with
  | empty =>
    intro R h d hm hr
    exact (emptyTest_sound D R h d hm hr).elim
  | box k =>
    intro R h d hm hr
    exact (hbox k).2 d hm (leafOK_sound D R _ h (hbox k).1 d hm hr)
  | hole k =>
    intro R h
    have h' : decide (holes[k]? = some R) = true := h
    rw [decide_eq_true_eq] at h'
    exact hholes R (List.mem_of_getElem? h')
  | split i xn xd ls l r ihl ihr =>
    intro R h d hm hr
    have h' : (Nat.blt i (lenR R) && Nat.blt 0 xd &&
        checkTree D bt holes l (setR R ((nthD R (⟨0, 1, false⟩, ⟨0, 1, false⟩) i).1, ⟨xn, xd, ls⟩) i) &&
        checkTree D bt holes r (setR R (⟨xn, xd, !ls⟩, (nthD R (⟨0, 1, false⟩, ⟨0, 1, false⟩) i).2) i))
        = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨⟨⟨hi, hxd⟩, hl⟩, hr'⟩ := h'
    rw [lenR_eq] at hi
    rw [nthD_eq, List.getD_eq_getElem _ _ hi, setR_eq] at hl hr'
    have hdl : i < d.length := by rw [← hr.length_eq]; exact hi
    have hRi := (List.forall₂_iff_get.1 hr).2 i hi hdl
    simp only [List.get_eq_getElem] at hRi
    have hxdQ : (0 : ℚ) < xd := by exact_mod_cast hxd
    by_cases hc : QB.Up ⟨xn, xd, ls⟩ d[i]
    · exact ihl _ hl d hm (InRegion_set R d hr i hi _ ⟨hRi.1, hc⟩)
    · refine ihr _ hr' d hm (InRegion_set R d hr i hi _ ⟨?_, hRi.2⟩)
      unfold QB.Up at hc
      unfold QB.Lo
      cases ls <;> simp_all

end PinwheelDensity.ExactRange.Cover.TS
end

-- ===== Solutions/Lib/ChunkSound.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.CS

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover
open PinwheelDensity.ExactRange.Cover.TS PinwheelDensity.ExactRange.Cover.WS

theorem wordOK_den (cs : List ℕ) (bs : List QB) (h : wordOK cs bs = true) : ∀ u ∈ bs, PD u := by
  unfold wordOK at h
  simp only [Bool.and_eq_true] at h
  intro u hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hu
  have := tasksOK_get cs _ bs 0 h.2 j hj
  unfold taskOK at this
  simp only [Bool.and_eq_true, Nat.blt_eq] at this
  exact this.1.2

theorem btOK_sound (D : Dom) (bt : BT) (h : btOK bt = true) :
    ∀ k, BoxGood RatSchedulable D (btGet bt k) := by
  induction bt with
  | leaf w b =>
    intro k
    have hw : wordOK w b = true := h
    exact ⟨wordOK_den w b hw, fun d hm hb => wordOK_sound w b hw d hb hm.2.2.1⟩
  | node l r ihl ihr =>
    have h' : (btOK l && btOK r) = true := h
    simp only [Bool.and_eq_true] at h'
    intro k
    show BoxGood RatSchedulable D
      (cond (Nat.beq (Nat.mod k 2) 0) (btGet l (Nat.div k 2)) (btGet r (Nat.div k 2)))
    cases Nat.beq (Nat.mod k 2) 0
    · exact ihr h'.2 _
    · exact ihl h'.1 _

/-- **Chunk soundness**: a valid coverage tree over certified words covers its region, given its
holes. -/
theorem chunk_sound (D : Dom) (bt : BT) (hbt : btOK bt = true) (holes : List Region)
    (hholes : ∀ H ∈ holes, Covered RatSchedulable D H) (T : CTree) (R : Region)
    (h : checkTree D bt holes T R = true) : Covered RatSchedulable D R :=
  checkTree_sound RatSchedulable D bt holes (btOK_sound D bt hbt) hholes T R h

/-- **Chunk soundness, general predicate**: the same for any property `S` implied by
schedulability; holes may be covered for `S` only. -/
theorem chunk_sound_gen (S : List ℚ → Prop) (hS : ∀ r, RatSchedulable r → S r) (D : Dom) (bt : BT)
    (hbt : btOK bt = true) (holes : List Region) (hholes : ∀ H ∈ holes, Covered S D H) (T : CTree)
    (R : Region) (h : checkTree D bt holes T R = true) : Covered S D R := by
  refine checkTree_sound S D bt holes (fun k => ?_) hholes T R h
  obtain ⟨h1, h2⟩ := btOK_sound D bt hbt k
  exact ⟨h1, fun d hm hb => hS _ (h2 d hm hb)⟩

end PinwheelDensity.ExactRange.Cover.CS
end


open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution (S : List ℚ → Prop) (hS : ∀ r, RatSchedulable r → S r) (D : Dom) (bt : BT)
    (hbt : btOK bt = true) (holes : List Region) (hholes : ∀ H ∈ holes, Covered S D H) (T : CTree)
    (R : Region) (h : checkTree D bt holes T R = true) : Covered S D R :=
  PinwheelDensity.ExactRange.Cover.CS.chunk_sound_gen S hS D bt hbt holes hholes T R h

