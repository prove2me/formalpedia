-- Prove2me | solution 1 for BatchMaxService.Metric.primTree_weight_le_walk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:24.715057+00:00
-- url     : https://prove2.me/submissions/ac6caced-f8f4-4be4-8654-02c5017a1d8b

import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

open BatchMaxService.Metric

namespace PrimW

variable {n : ℕ} [MetricSpace (Fin n)]

theorem wl_nil : walkLength ([] : List (Fin n)) = 0 := by simp [walkLength]

theorem wl_single (x : Fin n) : walkLength [x] = 0 := by simp [walkLength]

theorem wl_cons_cons (x y : Fin n) (l : List (Fin n)) :
    walkLength (x :: y :: l) = dist x y + walkLength (y :: l) := by
  simp [walkLength, List.zip_cons_cons]

theorem wl_nonneg (l : List (Fin n)) : 0 ≤ walkLength l := by
  unfold walkLength
  apply List.sum_nonneg
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨p, -, rfl⟩ := ha
  exact dist_nonneg

theorem wl_cons_le (x y : Fin n) (l : List (Fin n)) :
    walkLength (x :: l) ≤ dist x y + walkLength (y :: l) := by
  cases l with
  | nil => rw [wl_single, wl_single]; simp [dist_nonneg]
  | cons z l =>
    rw [wl_cons_cons, wl_cons_cons]
    linarith [dist_triangle x y z]

theorem wl_filter_cons (p : Fin n → Bool) :
    ∀ (L : List (Fin n)) (x : Fin n), walkLength (x :: L.filter p) ≤ walkLength (x :: L) := by
  intro L
  induction L with
  | nil => intro x; simp
  | cons y rest ih =>
    intro x
    by_cases hy : p y = true
    · rw [List.filter_cons_of_pos hy, wl_cons_cons, wl_cons_cons]
      linarith [ih y]
    · rw [List.filter_cons_of_neg hy]
      linarith [ih x, wl_cons_le x y rest, wl_cons_cons x y rest]

theorem wl_filter_le (p : Fin n → Bool) :
    ∀ (L : List (Fin n)), walkLength (L.filter p) ≤ walkLength L := by
  intro L
  induction L with
  | nil => simp
  | cons y rest ih =>
    by_cases hy : p y = true
    · rw [List.filter_cons_of_pos hy]; exact wl_filter_cons p rest y
    · rw [List.filter_cons_of_neg hy]
      cases rest with
      | nil => simp [wl_nil, wl_single]
      | cons z r2 =>
        rw [wl_cons_cons]; linarith [dist_nonneg (x := y) (y := z)]

end PrimW

namespace PrimW

theorem card_le_changes {α : Type} (f : α → ℕ) :
    ∀ L : List α, (L.map f).toFinset.card ≤ (L.zip L.tail).countP (fun p => f p.1 ≠ f p.2) + 1 := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => simp
    | cons y rest =>
      simp only [List.map_cons, List.toFinset_cons, List.tail_cons, List.zip_cons_cons] at ih ⊢
      by_cases hxy : f x = f y
      · have : insert (f x) (insert (f y) (List.map f rest).toFinset) =
            insert (f y) (List.map f rest).toFinset := by
          rw [hxy]; simp
        rw [this, List.countP_cons_of_neg (by simp [hxy])]
        exact ih
      · have := Finset.card_insert_le (f x) (insert (f y) (List.map f rest).toFinset)
        rw [List.countP_cons_of_pos (by simp [hxy])]
        omega

theorem le_changes {α : Type} (f : α → ℕ) (L : List α) (m : ℕ)
    (h : ∀ t ≤ m, ∃ x ∈ L, f x = t) :
    m ≤ (L.zip L.tail).countP (fun p => f p.1 ≠ f p.2) := by
  have hsub : Finset.range (m + 1) ⊆ (L.map f).toFinset := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := h t (by simpa [Nat.lt_succ_iff] using ht)
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨x, hx, rfl⟩
  have := Finset.card_le_card hsub
  have := card_le_changes f L
  simp at *
  omega

theorem sum_nonpos' : ∀ (l : List ℝ), (∀ x ∈ l, x ≤ 0) → l.sum ≤ 0 := by
  intro l
  induction l with
  | nil => simp
  | cons x rest ih =>
    intro h
    simp only [List.sum_cons]
    linarith [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem exists_max (l : List ℝ) (h : l ≠ []) : ∃ a ∈ l, ∀ x ∈ l, x ≤ a := by
  induction l with
  | nil => exact absurd rfl h
  | cons x rest ih =>
    by_cases hr : rest = []
    · subst hr; exact ⟨x, by simp, by simp⟩
    · obtain ⟨a, ha, hmax⟩ := ih hr
      refine ⟨max x a, ?_, ?_⟩
      · rcases le_total x a with hxa | hxa
        · rw [max_eq_right hxa]; exact List.mem_cons_of_mem _ ha
        · rw [max_eq_left hxa]; exact List.mem_cons_self
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_max_left _ _
        · exact le_trans (hmax y hy) (le_max_right _ _)

theorem dominate : ∀ (k : ℕ) (X Y : List ℝ), X.length ≤ k → (∀ x ∈ X, 0 ≤ x) → (∀ y ∈ Y, 0 ≤ y) →
    (∀ r : ℝ, 0 < r → X.countP (fun x => decide (r ≤ x)) ≤ Y.countP (fun y => decide (r ≤ y))) →
    X.sum ≤ Y.sum := by
  intro k
  induction k with
  | zero =>
    intro X Y hk _ hY _
    have : X = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simpa using List.sum_nonneg hY
  | succ k ih =>
    intro X Y hk hX hY hc
    by_cases hXn : X = []
    · subst hXn; simpa using List.sum_nonneg hY
    obtain ⟨a, ha, hamax⟩ := exists_max X hXn
    by_cases ha0 : a ≤ 0
    · have : X.sum ≤ 0 := sum_nonpos' X (fun x hx => le_trans (hamax x hx) ha0)
      linarith [List.sum_nonneg hY]
    push Not at ha0
    have hca := hc a ha0
    have hXa : 0 < X.countP (fun x => decide (a ≤ x)) :=
      List.countP_pos_iff.2 ⟨a, ha, by simp⟩
    obtain ⟨y0, hy0, hay0⟩ := List.countP_pos_iff.1 (lt_of_lt_of_le hXa hca)
    have hYn : Y ≠ [] := by intro h; subst h; simp at hy0
    obtain ⟨b, hb, hbmax⟩ := exists_max Y hYn
    have hab : a ≤ b := le_trans (by simpa using hay0) (hbmax y0 hy0)
    have pX := List.perm_cons_erase ha
    have pY := List.perm_cons_erase hb
    have hlen : (X.erase a).length ≤ k := by
      have := pX.length_eq; simp at this; omega
    have hIH := ih (X.erase a) (Y.erase b) hlen
      (fun x hx => hX x (List.mem_of_mem_erase hx))
      (fun y hy => hY y (List.mem_of_mem_erase hy)) (by
        intro r hr
        have h1 := pX.countP_eq (fun x => decide (r ≤ x))
        have h2 := pY.countP_eq (fun x => decide (r ≤ x))
        simp only [List.countP_cons] at h1 h2
        have h3 := hc r hr
        by_cases hra : r ≤ a
        · have hrb : r ≤ b := le_trans hra hab
          simp [hra, hrb] at h1 h2
          omega
        · push Not at hra
          have : (X.erase a).countP (fun x => decide (r ≤ x)) = 0 := by
            rw [List.countP_eq_zero]
            intro x hx
            have := hamax x (List.mem_of_mem_erase hx)
            simp; linarith
          omega)
    have s1 := pX.sum_eq
    have s2 := pY.sum_eq
    simp only [List.sum_cons] at s1 s2
    linarith

end PrimW

namespace PrimW

variable {n : ℕ} [MetricSpace (Fin n)]

def Good (A : Finset (Fin n)) : Finset (Fin n) → List (Fin n × Fin n) → Prop
  | _, [] => True
  | V, p :: rest => p.1 ∈ V ∧ p.2 ∈ A ∧ p.2 ∉ V ∧
      (∀ x ∈ V, ∀ y ∈ A, y ∉ V → dist p.1 p.2 ≤ dist x y) ∧ Good A (insert p.2 V) rest

open Classical in
noncomputable def lev (r : ℝ) : Finset (Fin n) → List (Fin n × Fin n) → Fin n → ℕ
  | _, [], _ => 0
  | V, p :: rest, x => (if r ≤ dist p.1 p.2 ∧ x ∉ V then 1 else 0) + lev r (insert p.2 V) rest x

theorem lev_zero (r : ℝ) : ∀ (steps : List (Fin n × Fin n)) (V : Finset (Fin n)) (x : Fin n),
    x ∈ V → lev r V steps x = 0 := by
  intro steps
  induction steps with
  | nil => intro V x _; simp [lev]
  | cons p rest ih =>
    intro V x hx
    simp only [lev]
    rw [if_neg (by tauto), ih (insert p.2 V) x (Finset.mem_insert_of_mem hx)]

theorem lev_sep (A : Finset (Fin n)) (r : ℝ) : ∀ (steps : List (Fin n × Fin n)) (V : Finset (Fin n)),
    Good A V steps → ∀ x ∈ A, ∀ y ∈ A, lev r V steps x ≠ lev r V steps y → r ≤ dist x y := by
  intro steps
  induction steps with
  | nil => intro V _ x _ y _ h; simp [lev] at h
  | cons p rest ih =>
    intro V hG x hx y hy hne
    obtain ⟨_, _, _, hmin, hG'⟩ := hG
    by_cases h' : lev r (insert p.2 V) rest x = lev r (insert p.2 V) rest y
    · simp only [lev, h'] at hne
      by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V <;> by_cases hr : r ≤ dist p.1 p.2 <;>
        simp [hxV, hyV, hr] at hne
      · exact le_trans hr (hmin x hxV y hy hyV)
      · rw [dist_comm]; exact le_trans hr (hmin y hyV x hx hxV)
    · exact ih _ hG' x hx y hy h'

theorem lev_onto (A : Finset (Fin n)) (r : ℝ) : ∀ (steps : List (Fin n × Fin n)) (V : Finset (Fin n)),
    V ⊆ A → V.Nonempty → Good A V steps →
    ∀ t ≤ steps.countP (fun p => decide (r ≤ dist p.1 p.2)), ∃ x ∈ A, lev r V steps x = t := by
  intro steps
  induction steps with
  | nil =>
    intro V hVA hVn _ t ht
    simp at ht; subst ht
    obtain ⟨x, hx⟩ := hVn
    exact ⟨x, hVA hx, by simp [lev]⟩
  | cons p rest ih =>
    intro V hVA hVn hG t ht
    obtain ⟨_, hvA, hvV, _, hG'⟩ := hG
    have hVA' : insert p.2 V ⊆ A := Finset.insert_subset hvA hVA
    have IH := ih (insert p.2 V) hVA' (Finset.insert_nonempty _ _) hG'
    rw [List.countP_cons] at ht
    by_cases hr : r ≤ dist p.1 p.2
    · simp only [hr, decide_true, if_true] at ht
      rcases t with _ | t'
      · obtain ⟨x, hx⟩ := hVn
        exact ⟨x, hVA hx, lev_zero r _ V x hx⟩
      · obtain ⟨y, hyA, hy⟩ := IH t' (by omega)
        by_cases hyV : y ∈ V
        · have h0 : lev r (insert p.2 V) rest y = 0 := lev_zero r _ _ y (Finset.mem_insert_of_mem hyV)
          have ht0 : t' = 0 := by omega
          subst ht0
          refine ⟨p.2, hvA, ?_⟩
          simp only [lev]
          rw [if_pos ⟨hr, hvV⟩, lev_zero r _ _ p.2 (Finset.mem_insert_self _ _)]
        · refine ⟨y, hyA, ?_⟩
          simp only [lev]
          rw [if_pos ⟨hr, hyV⟩, hy]; omega
    · simp only [hr, decide_false] at ht
      obtain ⟨y, hyA, hy⟩ := IH t (by simpa using ht)
      refine ⟨y, hyA, ?_⟩
      simp only [lev]
      rw [if_neg (by tauto), hy]; simp

theorem fold_aux : ∀ (es : List (Fin n × Fin n)) (best : Option (Fin n × Fin n)) (b : Fin n × Fin n),
    es.foldl (fun best e => match best with
      | none => some e
      | some b => if dist e.1 e.2 < dist b.1 b.2 then some e else some b) best = some b →
    (b ∈ es ∨ best = some b) ∧ (∀ e ∈ es, dist b.1 b.2 ≤ dist e.1 e.2) ∧
      (∀ c, best = some c → dist b.1 b.2 ≤ dist c.1 c.2) := by
  intro es
  induction es with
  | nil => intro best b h; simp at h; subst h; simp
  | cons e rest ih =>
    intro best b h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih _ b h
    cases best with
    | none =>
      simp only at h1 h3
      refine ⟨?_, ?_, by simp⟩
      · rcases h1 with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · simp at h1; subst h1; exact Or.inl List.mem_cons_self
      · intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · exact h3 _ rfl
        · exact h2 e' he'
    | some c =>
      simp only at h1 h3
      by_cases hlt : dist e.1 e.2 < dist c.1 c.2
      · rw [if_pos hlt] at h1 h3
        have hb := h3 e rfl
        refine ⟨?_, ?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · simp at h1; subst h1; exact Or.inl List.mem_cons_self
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact hb
          · exact h2 e' he'
        · intro c' hc'; simp at hc'; subst hc'; linarith
      · rw [if_neg hlt] at h1 h3
        have hb := h3 c rfl
        refine ⟨?_, ?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h1
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · push Not at hlt; linarith
          · exact h2 e' he'
        · intro c' hc'; simp at hc'; subst hc'; exact hb

theorem cheapest_spec (es : List (Fin n × Fin n)) (b : Fin n × Fin n) (h : cheapest es = some b) :
    b ∈ es ∧ ∀ e ∈ es, dist b.1 b.2 ≤ dist e.1 e.2 := by
  unfold cheapest at h
  obtain ⟨h1, h2, -⟩ := fold_aux es none b h
  exact ⟨by simpa using h1, h2⟩

theorem mem_crossing (A V : Finset (Fin n)) (x y : Fin n) :
    (x, y) ∈ crossing A V ↔ x ∈ V ∧ y ∈ A ∧ y ∉ V := by
  unfold crossing sitePairs
  simp

theorem trace (A : Finset (Fin n)) : ∀ (k : ℕ) (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n))),
    V ⊆ A → ∃ steps : List (Fin n × Fin n), Good A V steps ∧
      treeWeight (primLoop k A V E).1 ≤ (∑ e ∈ E, edgeLength e) +
        (steps.map fun p => dist p.1 p.2).sum := by
  intro k
  induction k with
  | zero => intro V E _; exact ⟨[], trivial, by simp [primLoop, treeWeight]⟩
  | succ k ih =>
    intro V E hVA
    simp only [primLoop]
    split
    · exact ⟨[], trivial, by simp [treeWeight]⟩
    · rename_i u v heq
      obtain ⟨hmem, hmin⟩ := cheapest_spec _ _ heq
      rw [mem_crossing] at hmem
      obtain ⟨huV, hvA, hvV⟩ := hmem
      obtain ⟨steps, hG, hw⟩ := ih (insert v V) (insert s(u, v) E) (Finset.insert_subset hvA hVA)
      refine ⟨(u, v) :: steps, ⟨huV, hvA, hvV, ?_, hG⟩, ?_⟩
      · intro x hx y hy hyV
        exact hmin (x, y) ((mem_crossing A V x y).2 ⟨hx, hy, hyV⟩)
      · have hsum : (∑ e ∈ insert s(u, v) E, edgeLength e) ≤ (∑ e ∈ E, edgeLength e) + dist u v := by
          have hl : edgeLength s(u, v) = dist u v := by simp [edgeLength]
          by_cases hin : s(u, v) ∈ E
          · rw [Finset.insert_eq_of_mem hin]; linarith [dist_nonneg (x := u) (y := v)]
          · rw [Finset.sum_insert hin, hl]; linarith
        simp only [List.map_cons, List.sum_cons]
        linarith

end PrimW

open PrimW in
theorem solution {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n))
    (hA : A.Nonempty) (L : List (Fin n)) (hL : ∀ x ∈ A, x ∈ L) :
    treeWeight (primTree A).1 ≤ walkLength L := by
  classical
  unfold primTree
  split
  · rename_i hnone
    exfalso
    rw [List.head?_eq_none_iff] at hnone
    have := Finset.length_sort (α := Fin n) (· ≤ ·) (s := A)
    rw [hnone] at this
    simp at this
    exact hA.ne_empty (Finset.card_eq_zero.1 this.symm)
  · rename_i r0 hr0
    simp only
    have hr0A : r0 ∈ A := by
      rw [List.head?_eq_some_iff] at hr0
      obtain ⟨tl, htl⟩ := hr0
      have : r0 ∈ A.sort (· ≤ ·) := by rw [htl]; exact List.mem_cons_self
      exact (Finset.mem_sort _).1 this
    obtain ⟨steps, hG, hw⟩ := trace A n {r0} ∅ (Finset.singleton_subset_iff.2 hr0A)
    simp only [Finset.sum_empty, zero_add] at hw
    set L' := L.filter (fun x => decide (x ∈ A)) with hL'
    have hL'A : ∀ x ∈ L', x ∈ A := by intro x hx; simpa [hL'] using (List.mem_filter.1 hx).2
    have hAL' : ∀ x ∈ A, x ∈ L' := by intro x hx; exact List.mem_filter.2 ⟨hL x hx, by simpa using hx⟩
    have hdom : (steps.map fun p => dist p.1 p.2).sum ≤ walkLength L' := by
      unfold walkLength
      apply dominate _ _ _ le_rfl
      · intro x hx; simp only [List.mem_map] at hx; obtain ⟨p, -, rfl⟩ := hx; exact dist_nonneg
      · intro x hx; simp only [List.mem_map] at hx; obtain ⟨p, -, rfl⟩ := hx; exact dist_nonneg
      · intro r hr
        rw [List.countP_map, List.countP_map]
        have h1 := le_changes (lev r {r0} steps) L' (steps.countP (fun p => decide (r ≤ dist p.1 p.2)))
          (by
            intro t ht
            obtain ⟨x, hxA, hx⟩ := lev_onto A r steps {r0} (Finset.singleton_subset_iff.2 hr0A)
              ⟨r0, Finset.mem_singleton_self _⟩ hG t ht
            exact ⟨x, hAL' x hxA, hx⟩)
        refine le_trans (le_trans ?_ h1) ?_
        · exact le_of_eq rfl
        · apply List.countP_mono_left
          intro p hp hne
          have hp1 : p.1 ∈ L' := List.of_mem_zip hp |>.1
          have hp2 : p.2 ∈ L' := List.mem_of_mem_tail (List.of_mem_zip hp |>.2)
          simp only [Function.comp, decide_eq_true_eq]
          simp only [ne_eq, decide_eq_true_eq] at hne
          exact lev_sep A r steps {r0} hG _ (hL'A _ hp1) _ (hL'A _ hp2) hne
    have := PrimW.wl_filter_le (fun x => decide (x ∈ A)) L
    rw [← hL'] at this
    linarith
