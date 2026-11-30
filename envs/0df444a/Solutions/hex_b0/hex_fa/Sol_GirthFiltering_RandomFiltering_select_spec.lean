-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.select_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:25:23.280804+00:00
-- url     : https://prove2.me/submissions/89f29235-18cd-4fa8-906e-4187f63b9fcb

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph

namespace GirthFiltering.RandomFiltering.SelectProof

open GirthFiltering.RandomFiltering

def Has {α : Type} (p : Charged α) (a : α) (c : ℕ) : Prop := ∀ n, p.run n = (a, n + c)

theorem has_pure {α : Type} (a : α) : Has (pure a : Charged α) a 0 := by
  intro n; rfl

theorem has_tick : Has tick () 1 := by
  intro n; rfl

theorem has_bind {α β : Type} {p : Charged α} {f : α → Charged β} {a : α} {b : β} {c d e : ℕ}
    (hp : Has p a c) (hf : Has (f a) b d) (he : c + d = e) : Has (p >>= f) b e := by
  intro n
  show (p.run n >>= fun x => (f x.1).run x.2) = _
  rw [hp n]
  show (f a).run (n + c) = _
  rw [hf (n + c), ← he, Nat.add_assoc]

theorem has_run {α : Type} {p : Charged α} {a : α} {c : ℕ} (h : Has p a c) :
    runCharged p = (a, c) := by
  have := h 0; simpa [runCharged] using this

theorem has_additive {α : Type} {p : Charged α} {a : α} {c : ℕ} (h : Has p a c) :
    CostAdditive p := by
  intro n; rw [has_run h]; exact h n

theorem has_cLength {α : Type} (xs : List α) : Has (cLength xs) xs.length (xs.length + 1) := by
  induction xs with
  | nil => exact has_bind has_tick (has_pure 0) rfl
  | cons x xs ih =>
    exact has_bind has_tick (has_bind ih (has_pure _) rfl) (by simp; omega)

theorem has_cGet {α : Type} (fb : α) (xs : List α) (k : ℕ) (hk : k < xs.length) :
    Has (cGet fb xs k) (xs[k]'hk) (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => exact has_bind has_tick (has_pure _) rfl
    | succ k =>
      simp at hk
      exact has_bind has_tick (ih k (by omega)) (by omega)

theorem has_cInsert (a : EReal) (bs : List EReal) :
    ∃ c, c ≤ bs.length + 1 ∧ Has (cInsert a bs) (bs.orderedInsert (· ≤ ·) a) c := by
  induction bs with
  | nil => exact ⟨1, le_refl _, has_bind has_tick (has_pure _) rfl⟩
  | cons b bs ih =>
    obtain ⟨c, hc, h⟩ := ih
    by_cases hab : a ≤ b
    · refine ⟨1, by simp, ?_⟩
      have : cInsert a (b :: bs) = (tick >>= fun _ => pure (a :: b :: bs)) := by
        simp [cInsert, hab]
      rw [this]
      exact has_bind has_tick (by simpa [List.orderedInsert, hab] using has_pure (a :: b :: bs)) rfl
    · refine ⟨1 + c, by simp; omega, ?_⟩
      have : cInsert a (b :: bs) = (tick >>= fun _ => (cInsert a bs >>= fun r => pure (b :: r))) := by
        simp [cInsert, hab]
      rw [this]
      exact has_bind has_tick (has_bind h (by simpa [List.orderedInsert, hab] using has_pure _) rfl) (by simp)


theorem has_cGet' {α : Type} (fb : α) (xs : List α) (k : ℕ) :
    ∃ c, c ≤ k + 1 ∧ Has (cGet fb xs k) (xs.getD k fb) c := by
  induction xs generalizing k with
  | nil => exact ⟨1, by omega, has_bind has_tick (has_pure _) rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨1, le_refl _, has_bind has_tick (has_pure _) rfl⟩
    | succ k =>
      obtain ⟨c, hc, h⟩ := ih k
      exact ⟨1 + c, by omega, has_bind has_tick (by simpa using h) rfl⟩

theorem has_cSmallSort (xs : List EReal) :
    ∃ c, c ≤ (xs.length + 1) ^ 2 ∧ Has (cSmallSort xs) (xs.insertionSort (· ≤ ·)) c := by
  induction xs with
  | nil => exact ⟨1, by simp, has_bind has_tick (has_pure _) rfl⟩
  | cons x xs ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨d, hd, h2⟩ := has_cInsert x (xs.insertionSort (· ≤ ·))
    refine ⟨1 + (c + d), ?_, has_bind has_tick (has_bind h (by simpa using h2) rfl) rfl⟩
    have : (xs.insertionSort (· ≤ ·)).length = xs.length := List.length_insertionSort _ _
    simp only [List.length_cons]
    rw [this] at hd
    nlinarith

/-- partition value -/
theorem has_cPartition (p : EReal) (xs : List EReal) :
    Has (cPartition p xs)
      (xs.filter (fun x => decide (x < p)), (xs.filter (fun x => decide (x < p))).length,
       xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x)),
       (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).length,
       xs.filter (fun x => decide (p < x))) (xs.length + 1) := by
  induction xs with
  | nil => exact has_bind has_tick (has_pure _) rfl
  | cons x xs ih =>
    refine has_bind has_tick (has_bind (d := 0) ih ?_ rfl) (by simp; omega)
    by_cases h1 : x < p
    · have h2 : ¬ p < x := fun h => absurd (lt_trans h1 h) (lt_irrefl _)
      simp only [h1, h2, if_false, if_true]
      simpa [List.filter_cons, h1, h2] using has_pure _
    · by_cases h2 : p < x
      · simp only [h1, h2, if_false, if_true]
        simpa [List.filter_cons, h1, h2] using has_pure _
      · have h3 : p ≤ x := not_lt.mp h1
        have h4 : x ≤ p := not_lt.mp h2
        simp only [h1, h2, if_false, if_true]
        simpa [List.filter_cons, h1, h2, h3, h4] using has_pure _


/-! Sorted-list counting -/

theorem sorted_count_le_get (s : List EReal) (hs : s.Pairwise (· ≤ ·)) (i : ℕ) (hi : i < s.length) :
    i + 1 ≤ s.countP (fun x => decide (x ≤ s[i])) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    rw [List.pairwise_cons] at hs
    cases i with
    | zero => simp [List.countP_cons]
    | succ j =>
      simp only [List.length_cons] at hi
      have h1 := ih hs.2 j (by omega)
      have hx : x ≤ t[j] := hs.1 _ (List.getElem_mem _)
      simp [List.countP_cons, hx]
      omega

theorem sorted_count_ge_get (s : List EReal) (hs : s.Pairwise (· ≤ ·)) (i : ℕ) (hi : i < s.length) :
    s.length - i ≤ s.countP (fun x => decide (s[i] ≤ x)) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    rw [List.pairwise_cons] at hs
    cases i with
    | zero =>
      have : (x :: t).countP (fun y => decide (x ≤ y)) = (x :: t).length := by
        rw [List.countP_eq_length]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · simpa using hs.1 y hy
      simp only [List.getElem_cons_zero]
      omega
    | succ j =>
      simp only [List.length_cons] at hi
      have h1 := ih hs.2 j (by omega)
      simp only [List.getElem_cons_succ, List.countP_cons, List.length_cons]
      omega

theorem sorted_count_lt_get (s : List EReal) (hs : s.Pairwise (· ≤ ·)) (i : ℕ) (hi : i < s.length) :
    s.countP (fun x => decide (x < s[i])) ≤ i := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    rw [List.pairwise_cons] at hs
    cases i with
    | zero =>
      have : (x :: t).countP (fun y => decide (y < x)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · simpa using hs.1 y hy
      simp only [List.getElem_cons_zero]
      omega
    | succ j =>
      simp only [List.length_cons] at hi
      have h1 := ih hs.2 j (by omega)
      simp only [List.getElem_cons_succ, List.countP_cons]
      split_ifs <;> omega

/-! Group medians -/

noncomputable def gmed (g : List EReal) : EReal :=
  (g.insertionSort (· ≤ ·)).getD (g.length / 2) ⊥

theorem gmed_mem (g : List EReal) (hg : g ≠ []) : gmed g ∈ g := by
  unfold gmed
  have hl : (g.insertionSort (· ≤ ·)).length = g.length := List.length_insertionSort _ _
  have hlt : g.length / 2 < (g.insertionSort (· ≤ ·)).length := by
    rw [hl]; have := List.length_pos_iff.mpr hg; omega
  rw [List.getD_eq_getElem _ _ hlt]
  exact (List.perm_insertionSort _ g).subset (List.getElem_mem _)

theorem gmed_up (g : List EReal) (hg : g ≠ []) (p : EReal) (hp : p ≤ gmed g) :
    g.length - g.length / 2 ≤ g.countP (fun x => decide (p ≤ x)) := by
  unfold gmed at hp
  set s := g.insertionSort (· ≤ ·)
  have hl : s.length = g.length := List.length_insertionSort _ _
  have hlt : g.length / 2 < s.length := by
    rw [hl]; have := List.length_pos_iff.mpr hg; omega
  rw [List.getD_eq_getElem _ _ hlt] at hp
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have h1 := sorted_count_ge_get s hs _ hlt
  have h2 : s.countP (fun x => decide (s[g.length / 2] ≤ x)) ≤ s.countP (fun x => decide (p ≤ x)) :=
    List.countP_mono_left (fun x _ hx => by simp at hx ⊢; exact le_trans hp hx)
  have h3 : s.countP (fun x => decide (p ≤ x)) = g.countP (fun x => decide (p ≤ x)) :=
    (List.perm_insertionSort _ g).countP_eq _
  omega

theorem gmed_down (g : List EReal) (hg : g ≠ []) (p : EReal) (hp : gmed g ≤ p) :
    g.length / 2 + 1 ≤ g.countP (fun x => decide (x ≤ p)) := by
  unfold gmed at hp
  set s := g.insertionSort (· ≤ ·)
  have hl : s.length = g.length := List.length_insertionSort _ _
  have hlt : g.length / 2 < s.length := by
    rw [hl]; have := List.length_pos_iff.mpr hg; omega
  rw [List.getD_eq_getElem _ _ hlt] at hp
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have h1 := sorted_count_le_get s hs _ hlt
  have h2 : s.countP (fun x => decide (x ≤ s[g.length / 2])) ≤ s.countP (fun x => decide (x ≤ p)) :=
    List.countP_mono_left (fun x _ hx => by simp at hx ⊢; exact le_trans hx hp)
  have h3 : s.countP (fun x => decide (x ≤ p)) = g.countP (fun x => decide (x ≤ p)) :=
    (List.perm_insertionSort _ g).countP_eq _
  omega

theorem short_facts (p : EReal) (g : List EReal) (hg : g ≠ []) (hl : g.length ≤ 4)
    (hprog : cGroupMedians g = (do
      tick
      let sorted ← cSmallSort g
      let n ← cLength g
      let v ← cGet ⊥ sorted (n / 2)
      return [v])) :
    ([gmed g] : List EReal).length = (g.length + 4) / 5 ∧ (∀ m ∈ [gmed g], m ∈ g) ∧
    3 * ([gmed g] : List EReal).countP (fun m => decide (p ≤ m)) ≤
      g.countP (fun x => decide (p ≤ x)) + 2 ∧
    3 * ([gmed g] : List EReal).countP (fun m => decide (m ≤ p)) ≤
      g.countP (fun x => decide (x ≤ p)) + 2 ∧
    ∃ c, c ≤ 40 * (g.length + 1) ∧ Has (cGroupMedians g) [gmed g] c := by
  have hpos := List.length_pos_iff.mpr hg
  refine ⟨by simp; omega, by simpa using gmed_mem g hg, ?_, ?_, ?_⟩
  · by_cases h : p ≤ gmed g
    · have := gmed_up g hg p h; rw [List.countP_cons, List.countP_nil]; simp only [h, decide_true, if_true]; omega
    · simp [h]
  · by_cases h : gmed g ≤ p
    · have := gmed_down g hg p h; rw [List.countP_cons, List.countP_nil]; simp only [h, decide_true, if_true]; omega
    · simp [h]
  · obtain ⟨c1, hc1, h1⟩ := has_cSmallSort g
    obtain ⟨c2, hc2, h2⟩ := has_cGet' (⊥ : EReal) (g.insertionSort (· ≤ ·)) (g.length / 2)
    refine ⟨1 + (c1 + ((g.length + 1) + (c2 + 0))), ?_, ?_⟩
    · have : (g.length + 1) ^ 2 ≤ 25 := by nlinarith
      omega
    · rw [hprog]
      exact has_bind has_tick (has_bind h1 (has_bind (has_cLength g) (has_bind h2 (has_pure _) rfl) rfl) rfl) rfl

noncomputable def meds : List EReal → List EReal
  | [] => []
  | a :: b :: c :: d :: e :: rest => gmed [a, b, c, d, e] :: meds rest
  | rest => [gmed rest]

theorem meds_facts (p : EReal) : ∀ (n : ℕ) (xs : List EReal), xs.length = n →
    (meds xs).length = (xs.length + 4) / 5 ∧ (∀ m ∈ meds xs, m ∈ xs) ∧
    3 * (meds xs).countP (fun m => decide (p ≤ m)) ≤ xs.countP (fun x => decide (p ≤ x)) + 2 ∧
    3 * (meds xs).countP (fun m => decide (m ≤ p)) ≤ xs.countP (fun x => decide (x ≤ p)) + 2 ∧
    ∃ c, c ≤ 40 * (xs.length + 1) ∧ Has (cGroupMedians xs) (meds xs) c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro xs hn
  match xs with
  | [] =>
    refine ⟨rfl, by simp [meds], by simp [meds], by simp [meds], 1, by simp, ?_⟩
    exact has_bind has_tick (has_pure _) rfl
  | [a] => exact short_facts p [a] (by simp) (by simp) rfl
  | [a, b] => exact short_facts p [a, b] (by simp) (by simp) rfl
  | [a, b, c] => exact short_facts p [a, b, c] (by simp) (by simp) rfl
  | [a, b, c, d] => exact short_facts p [a, b, c, d] (by simp) (by simp) rfl
  | a :: b :: c :: d :: e :: rest =>
    obtain ⟨i1, i2, i3, i4, cr, hcr, hr⟩ := ih rest.length (by simp at hn; omega) rest rfl
    have hm : meds (a :: b :: c :: d :: e :: rest) = gmed [a, b, c, d, e] :: meds rest := rfl
    have hsplit : a :: b :: c :: d :: e :: rest = [a, b, c, d, e] ++ rest := rfl
    have hg : ([a, b, c, d, e] : List EReal) ≠ [] := by simp
    rw [hm]
    refine ⟨by simp [i1]; omega, ?_, ?_, ?_, ?_⟩
    · intro m hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · have := gmed_mem _ hg; simp at this ⊢; tauto
      · simp [i2 m hm']
    · rw [hsplit, List.countP_append]
      by_cases h : p ≤ gmed [a, b, c, d, e]
      · have := gmed_up _ hg p h; simp only [List.length_cons, List.length_nil] at this
        generalize List.countP (fun x => decide (p ≤ x)) [a, b, c, d, e] = q at *
        simp only [List.countP_cons, h, decide_true, if_true]; omega
      · simp only [List.countP_cons (l := meds rest), h, decide_false]; simp; omega
    · rw [hsplit, List.countP_append]
      by_cases h : gmed [a, b, c, d, e] ≤ p
      · have := gmed_down _ hg p h; simp only [List.length_cons, List.length_nil] at this
        generalize List.countP (fun x => decide (x ≤ p)) [a, b, c, d, e] = q at *
        simp only [List.countP_cons, h, decide_true, if_true]; omega
      · simp only [List.countP_cons (l := meds rest), h, decide_false]; simp; omega
    · obtain ⟨c1, hc1, h1⟩ := has_cSmallSort [a, b, c, d, e]
      obtain ⟨c2, hc2, h2⟩ := has_cGet' (⊥ : EReal) ([a, b, c, d, e].insertionSort (· ≤ ·)) 2
      refine ⟨1 + (c1 + (c2 + (cr + 0))), ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil] at hc1 ⊢; omega
      · have hgm : gmed [a, b, c, d, e] =
            (List.insertionSort (· ≤ ·) [a, b, c, d, e]).getD 2 ⊥ := by unfold gmed; simp only [List.length_cons, List.length_nil]
        rw [hgm]
        exact has_bind has_tick (has_bind h1 (has_bind h2 (has_bind hr (has_pure _) rfl) rfl) rfl) rfl


/-! Order statistics -/

theorem isOS_iff (xs : List EReal) (k : ℕ) (v : EReal) :
    IsOrderStatistic xs k v ↔ v ∈ xs ∧ xs.countP (fun x => decide (x < v)) ≤ k ∧
      k < xs.countP (fun x => decide (x ≤ v)) := by
  simp only [IsOrderStatistic, List.countP_eq_length_filter]

theorem isOS_sorted (xs : List EReal) (k : ℕ) (hk : k < xs.length) :
    IsOrderStatistic xs k ((xs.insertionSort (· ≤ ·)).getD k ⊥) := by
  set s := xs.insertionSort (· ≤ ·)
  have hl : s.length = xs.length := List.length_insertionSort _ _
  have hlt : k < s.length := by rw [hl]; exact hk
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hp : s.Perm xs := List.perm_insertionSort _ _
  rw [List.getD_eq_getElem _ _ hlt, isOS_iff]
  refine ⟨hp.subset (List.getElem_mem _), ?_, ?_⟩
  · rw [← hp.countP_eq]; exact sorted_count_lt_get s hs k hlt
  · rw [← hp.countP_eq]; have := sorted_count_le_get s hs k hlt; omega

theorem count_split (p : EReal) (q : EReal → Bool) (xs : List EReal) :
    xs.countP q = (xs.filter (fun x => decide (x < p))).countP q +
      (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).countP q +
      (xs.filter (fun x => decide (p < x))).countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h1 : x < p
    · have h2 : ¬ p < x := fun h => absurd (lt_trans h1 h) (lt_irrefl _)
      rw [List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_neg (by simp [h1]),
        List.filter_cons_of_neg (by simpa using h2)]
      simp only [List.countP_cons, ih]; split_ifs <;> omega
    · by_cases h2 : p < x
      · rw [List.filter_cons_of_neg (by simpa using h1), List.filter_cons_of_neg (by simp [h2]),
          List.filter_cons_of_pos (by simpa using h2)]
        simp only [List.countP_cons, ih]; split_ifs <;> omega
      · rw [List.filter_cons_of_neg (by simpa using h1), List.filter_cons_of_pos (by simp [h1, h2]),
          List.filter_cons_of_neg (by simpa using h2)]
        simp only [List.countP_cons, ih]; split_ifs <;> omega

theorem eq_mem {p x : EReal} {xs : List EReal}
    (h : x ∈ xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))) : x = p := by
  simp only [List.mem_filter, decide_eq_true_eq] at h
  exact le_antisymm (not_lt.mp h.2.2) (not_lt.mp h.2.1)

theorem os_lo (p : EReal) (xs : List EReal) (k : ℕ) (v : EReal)
    (h : IsOrderStatistic (xs.filter (fun x => decide (x < p))) k v) : IsOrderStatistic xs k v := by
  rw [isOS_iff] at h ⊢
  obtain ⟨hv, h1, h2⟩ := h
  have hvp : v < p := by simpa using (List.mem_filter.mp hv).2
  refine ⟨(List.mem_filter.mp hv).1, ?_, ?_⟩
  · rw [count_split p]
    have e1 : (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).countP (fun x => decide (x < v)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; rw [eq_mem hx]; simpa using hvp.le
    have e2 : (xs.filter (fun x => decide (p < x))).countP (fun x => decide (x < v)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx
      have : p < x := by simpa using (List.mem_filter.mp hx).2
      simpa using (lt_trans hvp this).le
    omega
  · rw [count_split p]
    have e1 : (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).countP (fun x => decide (x ≤ v)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; rw [eq_mem hx]; simpa using hvp
    have e2 : (xs.filter (fun x => decide (p < x))).countP (fun x => decide (x ≤ v)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx
      have : p < x := by simpa using (List.mem_filter.mp hx).2
      simpa using (lt_trans hvp this)
    omega

theorem os_mid (p : EReal) (xs : List EReal) (k : ℕ) (hp : p ∈ xs)
    (h1 : (xs.filter (fun x => decide (x < p))).length ≤ k)
    (h2 : k < (xs.filter (fun x => decide (x < p))).length +
      (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).length) :
    IsOrderStatistic xs k p := by
  rw [isOS_iff]
  refine ⟨hp, ?_, ?_⟩
  · rw [count_split p]
    have e0 : (xs.filter (fun x => decide (x < p))).countP (fun x => decide (x < p)) =
        (xs.filter (fun x => decide (x < p))).length := by
      rw [List.countP_eq_length]; intro x hx; simpa using (List.mem_filter.mp hx).2
    have e1 : (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).countP (fun x => decide (x < p)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; rw [eq_mem hx]; simp
    have e2 : (xs.filter (fun x => decide (p < x))).countP (fun x => decide (x < p)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx
      have : p < x := by simpa using (List.mem_filter.mp hx).2
      simpa using this.le
    omega
  · rw [count_split p]
    have e0 : (xs.filter (fun x => decide (x < p))).countP (fun x => decide (x ≤ p)) =
        (xs.filter (fun x => decide (x < p))).length := by
      rw [List.countP_eq_length]; intro x hx
      have : x < p := by simpa using (List.mem_filter.mp hx).2
      simpa using this.le
    have e1 : (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).countP (fun x => decide (x ≤ p)) =
        (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).length := by
      rw [List.countP_eq_length]; intro x hx; rw [eq_mem hx]; simp
    omega

theorem os_hi (p : EReal) (xs : List EReal) (k : ℕ) (v : EReal)
    (h : IsOrderStatistic (xs.filter (fun x => decide (p < x))) k v) :
    IsOrderStatistic xs ((xs.filter (fun x => decide (x < p))).length +
      (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).length + k) v := by
  rw [isOS_iff] at h ⊢
  obtain ⟨hv, h1, h2⟩ := h
  have hvp : p < v := by simpa using (List.mem_filter.mp hv).2
  have e0 : ∀ q : EReal → Bool, (∀ x, x ≤ p → q x = true) →
      (xs.filter (fun x => decide (x < p))).countP q = (xs.filter (fun x => decide (x < p))).length ∧
      (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).countP q =
        (xs.filter (fun x => decide (¬ x < p ∧ ¬ p < x))).length := by
    intro q hq
    constructor
    · rw [List.countP_eq_length]; intro x hx
      have : x < p := by simpa using (List.mem_filter.mp hx).2
      exact hq x this.le
    · rw [List.countP_eq_length]; intro x hx; rw [eq_mem hx]; exact hq p le_rfl
  refine ⟨(List.mem_filter.mp hv).1, ?_, ?_⟩
  · rw [count_split p]
    obtain ⟨a1, a2⟩ := e0 (fun x => decide (x < v)) (fun x hx => by simpa using lt_of_le_of_lt hx hvp)
    omega
  · rw [count_split p]
    obtain ⟨a1, a2⟩ := e0 (fun x => decide (x ≤ v)) (fun x hx => by simpa using (lt_of_le_of_lt hx hvp).le)
    omega


/-! Cost recurrence -/

def AA : ℕ := 100 * 4 ^ 80

def Bnd (n : ℕ) : ℕ := if n < 80 then 100 * 4 ^ n else AA * (n + 1)

theorem AA_ge : 1000 ≤ AA := by unfold AA; norm_num

theorem Bnd_le (x : ℕ) : Bnd x ≤ AA * (x + 1) := by
  unfold Bnd
  split_ifs with h
  · have : 4 ^ x ≤ 4 ^ 80 := Nat.pow_le_pow_right (by norm_num) h.le
    calc 100 * 4 ^ x ≤ AA := by unfold AA; omega
      _ ≤ AA * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · exact le_rfl

theorem rec_bound (n M s cg cp cr : ℕ) (hn : 5 < n) (hM : M < n) (hs : s < n)
    (h10 : 10 * (M + s) ≤ 9 * n + 28) (hcg : cg ≤ 40 * (n + 1)) (hcp : cp ≤ Bnd M)
    (hcr : cr ≤ Bnd s) :
    1 + ((n + 1) + (cg + ((M + 1) + (cp + ((n + 1) + cr))))) ≤ Bnd n := by
  by_cases h80 : n < 80
  · have hB : Bnd n = 100 * 4 ^ n := by unfold Bnd; simp [h80]
    have hBM : Bnd M ≤ 100 * 4 ^ (n - 1) := by
      unfold Bnd; rw [if_pos (by omega)]
      have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show M ≤ n - 1 by omega); omega
    have hBs : Bnd s ≤ 100 * 4 ^ (n - 1) := by
      unfold Bnd; rw [if_pos (by omega)]
      have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show s ≤ n - 1 by omega); omega
    have h4 : 4 ^ n = 4 * 4 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hlt : n - 1 < 4 ^ (n - 1) := Nat.lt_pow_self (by norm_num)
    rw [hB, h4]; omega
  · have hB : Bnd n = AA * (n + 1) := by unfold Bnd; simp [h80]
    have hBM := Bnd_le M
    have hBs := Bnd_le s
    have hA := AA_ge
    rw [hB]
    have e1 : AA * (10 * (M + s)) ≤ AA * (9 * n + 28) := Nat.mul_le_mul_left _ h10
    have e2 : 1000 * (n - 38) ≤ AA * (n - 38) := Nat.mul_le_mul_right _ hA
    have e3 : AA * (n - 38) + AA * 38 = AA * n := by rw [← Nat.mul_add]; congr 1; omega
    have f1 : AA * (M + 1) = AA * M + AA := by ring
    have f2 : AA * (s + 1) = AA * s + AA := by ring
    have f3 : AA * (10 * (M + s)) = 10 * (AA * M) + 10 * (AA * s) := by ring
    have f4 : AA * (9 * n + 28) = 9 * (AA * n) + 28 * AA := by ring
    have f5 : AA * (n + 1) = AA * n + AA := by ring
    rw [f1] at hBM; rw [f2] at hBs; rw [f3, f4] at e1; rw [f5]
    generalize AA * M = aM at *
    generalize AA * s = aS at *
    generalize AA * n = aN at *
    generalize AA * (n - 38) = aK at *
    omega

theorem base_bound (n c1 c2 k : ℕ) (hn : n ≤ 5) (hk : k < n) (hc1 : c1 ≤ (n + 1) ^ 2)
    (hc2 : c2 ≤ k + 1) : 1 + ((n + 1) + (c1 + c2)) ≤ Bnd n := by
  unfold Bnd
  rw [if_pos (by omega)]
  have : (n + 1) ^ 2 ≤ 36 := by nlinarith
  have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  omega


theorem count_lt_ge (v : EReal) (xs : List EReal) :
    xs.countP (fun x => decide (x < v)) + xs.countP (fun x => decide (v ≤ x)) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases h : x < v
    · have h' : ¬ v ≤ x := not_le.mpr h
      simp only [h, h', decide_true, decide_false]; simp; omega
    · have h' : v ≤ x := not_lt.mp h
      simp only [h, h', decide_true, decide_false]; simp; omega

theorem count_le_gt (v : EReal) (xs : List EReal) :
    xs.countP (fun x => decide (x ≤ v)) + xs.countP (fun x => decide (v < x)) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases h : x ≤ v
    · have h' : ¬ v < x := not_lt.mpr h
      simp only [h, h', decide_true, decide_false]; simp; omega
    · have h' : v < x := not_le.mp h
      simp only [h, h', decide_true, decide_false]; simp; omega

theorem sel_main : ∀ (fuel : ℕ) (xs : List EReal) (k : ℕ), ∃ v c, Has (selectFuel fuel xs k) v c ∧
    (xs.length + 1 ≤ fuel → k < xs.length → IsOrderStatistic xs k v ∧ c ≤ Bnd xs.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs k
    exact ⟨⊥, 1, has_bind has_tick (has_pure _) rfl, fun h => by omega⟩
  | succ fuel ih =>
    intro xs k
    by_cases h5 : xs.length ≤ 5
    · obtain ⟨c1, hc1, h1⟩ := has_cSmallSort xs
      obtain ⟨c2, hc2, h2⟩ := has_cGet' (⊥ : EReal) (xs.insertionSort (· ≤ ·)) k
      refine ⟨_, 1 + ((xs.length + 1) + (c1 + c2)), ?_, fun hf hk => ⟨isOS_sorted xs k hk, ?_⟩⟩
      · refine has_bind has_tick (has_bind (has_cLength xs) ?_ rfl) rfl
        beta_reduce
        rw [if_pos h5]
        exact has_bind h1 h2 rfl
      · exact base_bound _ _ _ k h5 hk hc1 hc2
    · obtain ⟨-, -, -, -, cg, hcg, hg⟩ := meds_facts ⊥ _ xs rfl
      obtain ⟨vp, cp, hp, hpspec⟩ := ih (meds xs) ((meds xs).length / 2)
      obtain ⟨hML, hMmem, hU, hD, -⟩ := meds_facts vp _ xs rfl
      set lo := xs.filter (fun x => decide (x < vp)) with hlo
      set eq := xs.filter (fun x => decide (¬ x < vp ∧ ¬ vp < x)) with heq
      set hi := xs.filter (fun x => decide (vp < x)) with hhi
      have hpart := has_cPartition vp xs
      -- the continuation after partition
      have hcont : ∀ (r : ℕ) (vr : EReal) (cr : ℕ), Has
          (if k < lo.length then selectFuel fuel lo k
            else if k < lo.length + eq.length then pure vp
            else selectFuel fuel hi (k - lo.length - eq.length)) vr cr →
          Has (selectFuel (fuel + 1) xs k) vr
            (1 + ((xs.length + 1) + (cg + (((meds xs).length + 1) + (cp + ((xs.length + 1) + cr)))))) := by
        intro _ vr cr hr
        refine has_bind has_tick (has_bind (has_cLength xs) ?_ rfl) rfl
        beta_reduce
        rw [if_neg h5]
        exact has_bind hg (has_bind (has_cLength _) (has_bind hp (has_bind hpart hr rfl) rfl) rfl) rfl
      -- sizes
      have hM : (meds xs).length = (xs.length + 4) / 5 := hML
      have hlen := count_split vp (fun _ => true) xs
      simp only [List.countP_true] at hlen
      rw [← hlo, ← heq, ← hhi] at hlen
      have hlo_eq : lo.length = xs.countP (fun x => decide (x < vp)) := by
        rw [hlo, List.countP_eq_length_filter]
      have hhi_eq : hi.length = xs.countP (fun x => decide (vp < x)) := by
        rw [hhi, List.countP_eq_length_filter]
      have hlen' : lo.length + eq.length + hi.length = xs.length := by
        omega
      have c1 := count_lt_ge vp xs
      have c2 := count_le_gt vp xs
      have c3 := count_lt_ge vp (meds xs)
      have hn5 : 5 < xs.length := by omega
      have hMn : (meds xs).length < xs.length := by omega
      have hMpos : 0 < (meds xs).length := by omega
      -- facts valid when fuel is large enough
      have pivot_ok : xs.length + 1 ≤ fuel + 1 →
          vp ∈ xs ∧ 10 * ((meds xs).length + lo.length) ≤ 9 * xs.length + 28 ∧
          10 * ((meds xs).length + hi.length) ≤ 9 * xs.length + 28 ∧
          lo.length < xs.length ∧ hi.length < xs.length ∧ cp ≤ Bnd (meds xs).length := by
        intro hf
        obtain ⟨hos, hcp⟩ := hpspec (by omega) (by omega)
        rw [isOS_iff] at hos
        obtain ⟨hvm, hos1, hos2⟩ := hos
        have hvx : vp ∈ xs := hMmem _ hvm
        have p1 : 0 < xs.countP (fun x => decide (vp ≤ x)) :=
          List.countP_pos_iff.mpr ⟨vp, hvx, by simp⟩
        have p2 : 0 < xs.countP (fun x => decide (x ≤ vp)) :=
          List.countP_pos_iff.mpr ⟨vp, hvx, by simp⟩
        refine ⟨hvx, by omega, by omega, by omega, by omega, hcp⟩
      by_cases hk1 : k < lo.length
      · obtain ⟨vl, cl, hl, hlspec⟩ := ih lo k
        refine ⟨vl, _, hcont 0 vl cl (by rw [if_pos hk1]; exact hl), fun hf hk => ?_⟩
        obtain ⟨hvx, s1, s2, s3, s4, hcp⟩ := pivot_ok hf
        obtain ⟨hos, hcl⟩ := hlspec (by omega) hk1
        exact ⟨os_lo vp xs k vl hos, rec_bound _ _ _ _ _ _ hn5 hMn s3 (by omega) hcg hcp hcl⟩
      · by_cases hk2 : k < lo.length + eq.length
        · refine ⟨vp, _, hcont 0 vp 0 (by rw [if_neg hk1, if_pos hk2]; exact has_pure vp),
            fun hf hk => ?_⟩
          obtain ⟨hvx, s1, s2, s3, s4, hcp⟩ := pivot_ok hf
          exact ⟨os_mid vp xs k hvx (by rw [← hlo]; omega) hk2,
            rec_bound _ _ 0 _ _ _ hn5 hMn (by omega) (by omega) hcg hcp (Nat.zero_le _)⟩
        · obtain ⟨vh, ch, hh, hhspec⟩ := ih hi (k - lo.length - eq.length)
          refine ⟨vh, _, hcont 0 vh ch (by rw [if_neg hk1, if_neg hk2]; exact hh), fun hf hk => ?_⟩
          obtain ⟨hvx, s1, s2, s3, s4, hcp⟩ := pivot_ok hf
          obtain ⟨hos, hch⟩ := hhspec (by omega) (by omega)
          have := os_hi vp xs _ vh hos
          have hidx : lo.length + eq.length + (k - lo.length - eq.length) = k := by omega
          rw [hidx] at this
          exact ⟨this, rec_bound _ _ _ _ _ _ hn5 hMn s4 (by omega) hcg hcp hch⟩

end GirthFiltering.RandomFiltering.SelectProof

open GirthFiltering.RandomFiltering GirthFiltering.RandomFiltering.SelectProof in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      (∀ (xs : List EReal) (k : ℕ), CostAdditive (select xs k)) ∧
      ∀ (xs : List EReal) (k : ℕ), k < xs.length →
        IsOrderStatistic xs k (runCharged (select xs k)).1 ∧
        ((runCharged (select xs k)).2 : ℝ) ≤ C * (xs.length + 1 : ℕ) := by
  have key : ∀ (xs : List EReal) (k : ℕ), ∃ v c, Has (select xs k) v c ∧
      (k < xs.length → IsOrderStatistic xs k v ∧ c ≤ (AA + 1) * (xs.length + 1)) := by
    intro xs k
    obtain ⟨v, c, h, hspec⟩ := sel_main (2 * xs.length + 10) xs k
    refine ⟨v, _, has_bind (has_cLength xs) h rfl, fun hk => ?_⟩
    obtain ⟨hos, hc⟩ := hspec (by omega) hk
    have := Bnd_le xs.length
    refine ⟨hos, ?_⟩
    have e : (AA + 1) * (xs.length + 1) = AA * (xs.length + 1) + (xs.length + 1) := by ring
    omega
  refine ⟨((AA + 1 : ℕ) : ℝ), by positivity, ?_, ?_⟩
  · intro xs k
    obtain ⟨v, c, h, -⟩ := key xs k
    exact has_additive h
  · intro xs k hk
    obtain ⟨v, c, h, hspec⟩ := key xs k
    rw [has_run h]
    obtain ⟨hos, hc⟩ := hspec hk
    refine ⟨hos, ?_⟩
    have : ((c : ℕ) : ℝ) ≤ (((AA + 1) * (xs.length + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_mul] using this
