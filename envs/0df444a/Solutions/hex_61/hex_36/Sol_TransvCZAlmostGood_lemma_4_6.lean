-- Prove2me | solution 1 for TransvCZAlmostGood.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:22:12.46083+00:00
-- url     : https://prove2.me/submissions/73e82a20-43fe-40f6-9e99-ba7de59079fe

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

open TransvCZAlmostGood RandProdExp.TwoSided

namespace A4Eps

variable {t n : ℕ}

lemma update_eq_self (j : Fin t) (x y : Fin t → Fin n) (hy : y ∈ axisLine j x) :
    Function.update x j (y j) = y := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · rw [Function.update_of_ne hk]; exact (hy k hk).symm

lemma line_eq (S : Set (Fin t → Fin n)) (j : Fin t) (x : Fin t → Fin n) :
    S ∩ axisLine j x = (fun a => Function.update x j a) '' {a | Function.update x j a ∈ S} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hyS, hy⟩
    have := update_eq_self j x y hy
    exact ⟨y j, by rw [this]; exact hyS, this⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨ha, fun k hk => ?_⟩
    rw [Function.update_of_ne hk]

lemma ncard_line (S : Set (Fin t → Fin n)) (j : Fin t) (x : Fin t → Fin n) :
    (S ∩ axisLine j x).ncard = {a | Function.update x j a ∈ S}.ncard := by
  rw [line_eq, Set.ncard_image_of_injective]
  intro a b h
  have := congrFun h j
  simpa using this

lemma line_sub (S : Set (Fin t → Fin n)) (j : Fin t) (x : Fin t → Fin n) :
    axisLine j x ⊆ S ↔ ∀ a, Function.update x j a ∈ S := by
  constructor
  · intro h a
    apply h
    intro k hk
    rw [Function.update_of_ne hk]
  · intro h y hy
    rw [← update_eq_self j x y hy]; exact h _

lemma epsClosed_iff (ε : ℝ) (S : Set (Fin t → Fin n)) :
    EpsClosed ε S ↔ ∀ j x, (∀ a, Function.update x j a ∈ S) ∨
      (({a | Function.update x j a ∈ S}.ncard : ℕ) : ℝ) < ε * n := by
  unfold EpsClosed
  simp only [line_sub, ncard_line]

lemma mem_axisLine_self (j : Fin t) (x : Fin t → Fin n) : x ∈ axisLine j x := fun _ _ => rfl

lemma axisLine_eq_of_mem {j : Fin t} {x p : Fin t → Fin n} (hp : p ∈ axisLine j x) :
    axisLine j x = axisLine j p := by
  ext y
  constructor
  · intro hy k hk; rw [hy k hk, hp k hk]
  · intro hy k hk; rw [hy k hk, hp k hk]

lemma lineUnion_sub (M : Set (Fin t → Fin n)) : lineUnion M ⊆ M := by
  intro y hy
  simp only [lineUnion, Set.mem_iUnion] at hy
  obtain ⟨j, x, hsub, hy⟩ := hy
  exact hsub hy

lemma line_sub_lineUnion (M : Set (Fin t → Fin n)) (j : Fin t) (x : Fin t → Fin n)
    (h : axisLine j x ⊆ M) : axisLine j x ⊆ lineUnion M := by
  intro y hy
  simp only [lineUnion, Set.mem_iUnion]
  exact ⟨j, x, h, hy⟩

/-- Part 1: cross sections of an `ε`-closed set are `ε`-closed. -/
lemma cross_closed (ε : ℝ) (M : Set (Fin 3 → Fin n)) (hM : EpsClosed ε M) (j : Fin 3)
    (a : Fin n) : EpsClosed ε (crossSection j a M) := by
  rw [epsClosed_iff] at hM ⊢
  intro j' q
  have key : ∀ b, (Function.update q j' b ∈ crossSection j a M) ↔
      Function.update (Fin.insertNth j a q) (j.succAbove j') b ∈ M := by
    intro b
    show Fin.insertNth j a (Function.update q j' b) ∈ M ↔ _
    rw [Fin.insertNth_update]
  simp only [key]
  exact hM (j.succAbove j') (Fin.insertNth j a q)

/-- Part 2: the union of the full lines is `ε`-closed. -/
lemma lineUnion_closed {ε : ℝ} {M : Set (Fin t → Fin n)} (hM : EpsClosed ε M) :
    EpsClosed ε (lineUnion M) := by
  intro j x
  rcases hM j x with h | h
  · left; exact line_sub_lineUnion M j x h
  · right
    calc ((lineUnion M ∩ axisLine j x).ncard : ℝ) ≤ (M ∩ axisLine j x).ncard := by
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ (lineUnion_sub M))
      _ < ε * n := h

/-- Part 2: the sparse part is `ε`-closed. -/
lemma sparse_closed {ε : ℝ} (hε : 0 < ε) {M : Set (Fin t → Fin n)} (hM : EpsClosed ε M) :
    EpsClosed ε (sparsePart M) := by
  intro j x
  right
  have hn : 0 < n := (x j).pos
  rcases hM j x with h | h
  · have : sparsePart M ∩ axisLine j x = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy hyl
      exact hy.2 (line_sub_lineUnion M j x h hyl)
    rw [this, Set.ncard_empty]
    push_cast
    positivity
  · calc ((sparsePart M ∩ axisLine j x).ncard : ℝ) ≤ (M ∩ axisLine j x).ncard := by
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.diff_subset)
      _ < ε * n := h

/-- Part 3: sectional graphs are `ε`-closed. -/
lemma sect_closed {ε : ℝ} {M : Set (Fin 3 → Fin n)} (hM : EpsClosed ε M) (j : Fin 3) :
    EpsClosed ε (sectionalGraph j M) := by
  rw [epsClosed_iff] at hM ⊢
  intro j' q
  by_cases hbig : (({b | Function.update q j' b ∈ sectionalGraph j M}.ncard : ℕ) : ℝ) < ε * n
  · right; exact hbig
  · left
    push Not at hbig
    intro b c
    rw [Fin.insertNth_update]
    rcases hM (j.succAbove j') (Fin.insertNth j c q) with h | h
    · exact h b
    · exfalso
      have hsub : {b | Function.update q j' b ∈ sectionalGraph j M} ⊆
          {b | Function.update (Fin.insertNth j c q) (j.succAbove j') b ∈ M} := by
        intro b' hb'
        have := hb' c
        simp only [Set.mem_setOf_eq]
        rw [← Fin.insertNth_update]; exact this
      have h1 := Set.ncard_le_ncard hsub
      have h2 : (({b | Function.update q j' b ∈ sectionalGraph j M}.ncard : ℕ) : ℝ) ≤
          (({b | Function.update (Fin.insertNth j c q) (j.succAbove j') b ∈ M}.ncard : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith

lemma third_dir : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧
    ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by decide

lemma two_dirs : ∀ j : Fin 3, ∃ i1 i2 : Fin 3, i1 ≠ j ∧ i2 ≠ j ∧
    ∀ m : Fin 3, m ≠ j → m = i1 ∨ m = i2 := by decide

lemma other_dir : ∀ j : Fin 3, ∃ i : Fin 3, i ≠ j := by decide

/-- Few sparse lines in a fixed direction cross a given line. -/
lemma sparse_cross_count {ε : ℝ} (hε : 0 < ε) {M : Set (Fin 3 → Fin n)} (hM : EpsClosed ε M)
    (j : Fin 3) (x : Fin 3 → Fin n) (i : Fin 3) (hij : i ≠ j) :
    (({a | IsSparseLine M i (Function.update x j a)}.ncard : ℕ) : ℝ) < ε * n := by
  have hn : 0 < n := (x j).pos
  by_contra hbig
  push Not at hbig
  obtain ⟨k, hki, hkj, hall⟩ := third_dir i j hij
  have hplane : ∀ y : Fin 3 → Fin n, y k = x k → y ∈ lineUnion M := by
    intro y hy
    have hline : axisLine j y ⊆ M := by
      rcases hM j y with h | h
      · exact h
      · exfalso
        rw [ncard_line] at h
        have hsub : {a | IsSparseLine M i (Function.update x j a)} ⊆
            {a | Function.update y j a ∈ M} := by
          intro a ha
          apply ha.1
          intro m hm
          rcases hall m with rfl | rfl | rfl
          · exact absurd rfl hm
          · simp
          · rw [Function.update_of_ne hkj, Function.update_of_ne hkj, hy]
        have h1 := Set.ncard_le_ncard hsub
        have h2 : (({a | IsSparseLine M i (Function.update x j a)}.ncard : ℕ) : ℝ) ≤
            (({a | Function.update y j a ∈ M}.ncard : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
    exact line_sub_lineUnion M j y hline (mem_axisLine_self j y)
  have hdense : x k ∈ denseIdx k M := fun y hy => hplane y hy
  have hne : {a | IsSparseLine M i (Function.update x j a)}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.ncard_empty] at hbig
    push_cast at hbig
    have : 0 < ε * n := by positivity
    linarith
  obtain ⟨a, ha⟩ := hne
  apply ha.2
  intro z hz
  refine ⟨k, ?_⟩
  have : z k = x k := by
    rw [hz k hki, Function.update_of_ne hkj]
  show z k ∈ denseIdx k M
  rw [this]; exact hdense

/-- The number of cross points on a line is less than `2εn`. -/
lemma cross_count {ε : ℝ} (hε : 0 < ε) {M : Set (Fin 3 → Fin n)} (hM : EpsClosed ε M)
    (j : Fin 3) (x : Fin 3 → Fin n) :
    (({a | Function.update x j a ∈ crossPart M}.ncard : ℕ) : ℝ) < 2 * ε * n := by
  obtain ⟨i1, i2, h1, h2, hcov⟩ := two_dirs j
  have hsub : {a | Function.update x j a ∈ crossPart M} ⊆
      {a | IsSparseLine M i1 (Function.update x j a)} ∪
        {a | IsSparseLine M i2 (Function.update x j a)} := by
    intro a ha
    obtain ⟨j₁, j₂, x₁, x₂, hs1, hs2, hne, hp1, hp2⟩ := ha
    have e1 : axisLine j₁ x₁ = axisLine j₁ (Function.update x j a) := axisLine_eq_of_mem hp1
    have e2 : axisLine j₂ x₂ = axisLine j₂ (Function.update x j a) := axisLine_eq_of_mem hp2
    have hj12 : j₁ ≠ j₂ := by
      intro h; apply hne; rw [e1, e2, h]
    have hs1' : IsSparseLine M j₁ (Function.update x j a) := by
      unfold IsSparseLine at hs1 ⊢; rw [← e1]; exact hs1
    have hs2' : IsSparseLine M j₂ (Function.update x j a) := by
      unfold IsSparseLine at hs2 ⊢; rw [← e2]; exact hs2
    by_cases hj1 : j₁ = j
    · have hj2 : j₂ ≠ j := fun h => hj12 (hj1.trans h.symm)
      rcases hcov j₂ hj2 with h | h
      · left; rw [← h]; exact hs2'
      · right; rw [← h]; exact hs2'
    · rcases hcov j₁ hj1 with h | h
      · left; rw [← h]; exact hs1'
      · right; rw [← h]; exact hs1'
  calc (({a | Function.update x j a ∈ crossPart M}.ncard : ℕ) : ℝ)
      ≤ (({a | IsSparseLine M i1 (Function.update x j a)} ∪
          {a | IsSparseLine M i2 (Function.update x j a)}).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub
    _ ≤ (({a | IsSparseLine M i1 (Function.update x j a)}.ncard : ℕ) : ℝ) +
          (({a | IsSparseLine M i2 (Function.update x j a)}.ncard : ℕ) : ℝ) := by
        exact_mod_cast Set.ncard_union_le _ _
    _ < ε * n + ε * n :=
        add_lt_add (sparse_cross_count hε hM j x i1 h1) (sparse_cross_count hε hM j x i2 h2)
    _ = 2 * ε * n := by ring

/-- Part 4: `L_cross(M)` is `2ε`-closed. -/
lemma cross_closed2 {ε : ℝ} (hε : 0 < ε) {M : Set (Fin 3 → Fin n)} (hM : EpsClosed ε M) :
    EpsClosed (2 * ε) (crossPart M) := by
  intro j x
  right
  rw [ncard_line]
  exact cross_count hε hM j x

/-- Part 4: `L_cross(M) ∪ L_dense(M)` is `3ε`-closed. -/
lemma crossDense_closed3 {ε : ℝ} (hε : 0 < ε) {M : Set (Fin 3 → Fin n)} (hM : EpsClosed ε M) :
    EpsClosed (3 * ε) (crossPart M ∪ densePart M) := by
  intro j x
  by_cases hline : axisLine j x ⊆ crossPart M ∪ densePart M
  · left; exact hline
  · right
    rw [ncard_line]
    have hnd : ∀ i, i ≠ j → x i ∉ denseIdx i M := by
      intro i hij hi
      apply hline
      intro y hy
      right
      exact ⟨i, by rw [hy i hij]; exact hi⟩
    have hD : {a | Function.update x j a ∈ densePart M} ⊆ denseIdx j M := by
      intro a ha
      obtain ⟨i, hi⟩ := ha
      by_cases hij : i = j
      · subst hij; simpa using hi
      · rw [Function.update_of_ne hij] at hi; exact absurd hi (hnd i hij)
    have hDsmall : (((denseIdx j M).ncard : ℕ) : ℝ) < ε * n := by
      by_contra hbig
      push Not at hbig
      have hall : ∀ y : Fin 3 → Fin n, y ∈ lineUnion M := by
        intro y
        have hlineM : axisLine j y ⊆ M := by
          rcases hM j y with h | h
          · exact h
          · exfalso
            rw [ncard_line] at h
            have hsub : denseIdx j M ⊆ {a | Function.update y j a ∈ M} := by
              intro a ha
              apply lineUnion_sub M
              apply ha
              simp
            have h1 := Set.ncard_le_ncard hsub
            have h2 : (((denseIdx j M).ncard : ℕ) : ℝ) ≤
                (({a | Function.update y j a ∈ M}.ncard : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
        exact line_sub_lineUnion M j y hlineM (mem_axisLine_self j y)
      obtain ⟨i, hij⟩ := other_dir j
      exact hnd i hij (fun y _ => hall y)
    have hsub : {a | Function.update x j a ∈ crossPart M ∪ densePart M} ⊆
        {a | Function.update x j a ∈ crossPart M} ∪ denseIdx j M := by
      intro a ha
      rcases ha with h | h
      · left; exact h
      · right; exact hD h
    calc (({a | Function.update x j a ∈ crossPart M ∪ densePart M}.ncard : ℕ) : ℝ)
        ≤ (({a | Function.update x j a ∈ crossPart M} ∪ denseIdx j M).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub
      _ ≤ (({a | Function.update x j a ∈ crossPart M}.ncard : ℕ) : ℝ) +
            (((denseIdx j M).ncard : ℕ) : ℝ) := by
          exact_mod_cast Set.ncard_union_le _ _
      _ < 2 * ε * n + ε * n := add_lt_add (cross_count hε hM j x) hDsmall
      _ = 3 * ε * n := by ring

end A4Eps

open A4Eps in
/-- Lemma 4.6: combinatorics of an `ϵ`-closed set `M ⊆ [n]^3`. -/
theorem solution (n : ℕ) (ε : ℝ) (hε : 0 < ε) (M : Set (Fin 3 → Fin n)) (hM : EpsClosed ε M) :
    (∀ (j : Fin 3) (a : Fin n), EpsClosed ε (crossSection j a M)) ∧
    (EpsClosed ε (lineUnion M) ∧ EpsClosed ε (sparsePart M) ∧
      ∀ (j : Fin 3) (a : Fin n), EpsClosed ε (crossSection j a (lineUnion M)) ∧
        EpsClosed ε (crossSection j a (sparsePart M))) ∧
    (∀ j : Fin 3, EpsClosed ε (sectionalGraph j M)) ∧
    EpsClosed (2 * ε) (crossPart M) ∧ EpsClosed (3 * ε) (crossPart M ∪ densePart M) :=
  ⟨fun j a => cross_closed ε M hM j a,
    ⟨lineUnion_closed hM, sparse_closed hε hM, fun j a =>
      ⟨cross_closed ε _ (lineUnion_closed hM) j a, cross_closed ε _ (sparse_closed hε hM) j a⟩⟩,
    fun j => sect_closed hM j, cross_closed2 hε hM, crossDense_closed3 hε hM⟩
