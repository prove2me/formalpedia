-- Prove2me | solution 1 for SampleCRS.AlmostGreedy.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:16:54.734305+00:00
-- url     : https://prove2.me/submissions/53ff59b9-0039-4b2f-a963-dc69688bb524

import Mathlib
import Definitions.hex_fb.hex_92.Def_SampleCRS_AlmostGreedy_experiment
import Definitions.hex_06.hex_3c.Def_SampleCRS_AlmostGreedy_h
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_b2.hex_ea.Def_StaticProphetSec_poisE
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma

namespace Sol_SCRS_eq_4
open SampleCRS.AlmostGreedy

/-! ## Part 1: the fold of Algorithm 4 -/

/-- Number of active elements strictly before the first occurrence of `e` in a list. -/
def bef {n : ℕ} (X : Fin n → Bool) (e : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | a :: l => if a = e then 0 else (if X a = true then 1 else 0) + bef X e l

/-- Number of active elements in a list. -/
def cnt {n : ℕ} (X : Fin n → Bool) : List (Fin n) → ℕ
  | [] => 0
  | a :: l => (if X a = true then 1 else 0) + cnt X l

lemma cnt_append {n : ℕ} (X : Fin n → Bool) (l ys : List (Fin n)) :
    cnt X (l ++ ys) = cnt X l + cnt X ys := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih => simp only [List.cons_append, cnt, ih]; omega

lemma bef_append_mem {n : ℕ} (X : Fin n → Bool) (e : Fin n) (l ys : List (Fin n))
    (he : e ∈ l) : bef X e (l ++ ys) = bef X e l := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    simp only [List.cons_append, bef]
    by_cases h : a = e
    · simp [h]
    · have : e ∈ l := by
        rcases List.mem_cons.mp he with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simp [h, ih this]

lemma bef_append_not {n : ℕ} (X : Fin n → Bool) (e : Fin n) (l ys : List (Fin n))
    (he : e ∉ l) : bef X e (l ++ ys) = cnt X l + bef X e ys := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    simp only [List.cons_append, bef, cnt]
    have h : a ≠ e := fun h => he (h ▸ List.mem_cons_self)
    have he' : e ∉ l := fun h' => he (List.mem_cons_of_mem _ h')
    simp only [h, if_false, ih he']
    omega

lemma bef_single {n : ℕ} (X : Fin n → Bool) (x : Fin n) : bef X x [x] = 0 := by
  simp [bef]

lemma bef_lt_cnt {n : ℕ} (X : Fin n → Bool) (e : Fin n) (l : List (Fin n))
    (he : e ∈ l) (hX : X e = true) : bef X e l < cnt X l := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    simp only [bef, cnt]
    by_cases h : a = e
    · subst h; simp [hX]
    · have : e ∈ l := by
        rcases List.mem_cons.mp he with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simp only [h, if_false]
      have := ih this
      omega

lemma bef_map {n : ℕ} (X : Fin n → Bool) (f : Fin n → Fin n) (hf : Function.Injective f)
    (hX : ∀ a, X (f a) = X a) (e : Fin n) (l : List (Fin n)) :
    bef X (f e) (l.map f) = bef X e l := by
  induction l with
  | nil => simp [bef]
  | cons a l ih =>
    simp only [List.map_cons, bef, hf.eq_iff, hX, ih]

/-- The rank-(k-1) active element exists and had a positive sample. -/
def B {n : ℕ} (k : ℕ) (X Y : Fin n → Bool) (l : List (Fin n)) : Prop :=
  ∃ j ∈ l, X j = true ∧ bef X j l = k - 1 ∧ Y j = true

/-- Acceptance predicate in terms of ranks. -/
def acc {n : ℕ} (k : ℕ) (X Y : Fin n → Bool) (Q : Bool) (l : List (Fin n)) (e : Fin n) : Prop :=
  X e = true ∧ (bef X e l < k - 1 ∨ (bef X e l = k - 1 ∧ ¬(Y e = true ∧ Q = false)) ∨
    (bef X e l = k ∧ Q = false ∧ B k X Y l))

lemma B_append {n : ℕ} (k : ℕ) (X Y : Fin n → Bool) (l : List (Fin n)) (x : Fin n)
    (hx : x ∉ l) :
    B k X Y (l ++ [x]) ↔ B k X Y l ∨ (X x = true ∧ cnt X l = k - 1 ∧ Y x = true) := by
  unfold B
  constructor
  · rintro ⟨j, hj, h1, h2, h3⟩
    rcases List.mem_append.mp hj with hj | hj
    · left; exact ⟨j, hj, h1, by rwa [bef_append_mem _ _ _ _ hj] at h2, h3⟩
    · simp at hj; subst hj
      right; refine ⟨h1, ?_, h3⟩
      rw [bef_append_not _ _ _ _ hx, bef_single] at h2; simpa using h2
  · rintro (⟨j, hj, h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨j, List.mem_append_left _ hj, h1, by rw [bef_append_mem _ _ _ _ hj]; exact h2, h3⟩
    · exact ⟨x, by simp, h1, by rw [bef_append_not _ _ _ _ hx, bef_single]; simpa using h2, h3⟩

lemma B_lt {n : ℕ} (k : ℕ) (X Y : Fin n → Bool) (l : List (Fin n)) (h : B k X Y l) :
    k - 1 < cnt X l := by
  obtain ⟨j, hj, h1, h2, _⟩ := h
  have := bef_lt_cnt X j l hj h1
  omega

lemma cnt_append_single {n : ℕ} (X : Fin n → Bool) (l : List (Fin n)) (x : Fin n) :
    cnt X (l ++ [x]) = cnt X l + (if X x = true then 1 else 0) := by
  rw [cnt_append]; simp [cnt]

open Classical in
/-- The state invariant of the fold. -/
theorem fold_inv {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (X Y : Fin n → Bool) (Q : Bool)
    (l : List (Fin n)) (hl : l.Nodup) :
    ((l.foldl (step k X Y Q) (∅, false)).2 = true ↔ B k X Y l) ∧
    (l.foldl (step k X Y Q) (∅, false)).1.card =
      (if cnt X l < k then cnt X l else
        if cnt X l = k ∧ B k X Y l ∧ Q = false then k - 1 else k) ∧
    ∀ e, e ∈ (l.foldl (step k X Y Q) (∅, false)).1 ↔ e ∈ l ∧ acc k X Y Q l e := by
  induction l using List.reverseRecOn with
  | nil => simp [B, cnt]; omega
  | append_singleton l x ih =>
    have hx : x ∉ l := by
      have := (List.nodup_append.mp hl).2.2
      intro h; exact this x h x (by simp) rfl
    have hl' : l.Nodup := (List.nodup_append.mp hl).1
    obtain ⟨ih1, ih2, ih3⟩ := ih hl'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := l.foldl (step k X Y Q) (∅, false) with hst
    have hxS : x ∉ st.1 := fun h => hx ((ih3 x).mp h).1
    have hBc := B_lt k X Y l
    -- membership of old elements is unchanged
    have hacc_old : ∀ e ∈ l, (acc k X Y Q (l ++ [x]) e ↔ acc k X Y Q l e) := by
      intro e he
      unfold acc
      rw [bef_append_mem _ _ _ _ he, B_append _ _ _ _ _ hx]
      constructor
      · rintro ⟨h1, h2 | h2 | ⟨h3, h4, h5 | h5⟩⟩
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr (Or.inl h2)⟩
        · exact ⟨h1, Or.inr (Or.inr ⟨h3, h4, h5⟩)⟩
        · have := bef_lt_cnt X e l he h1; omega
      · rintro ⟨h1, h2 | h2 | ⟨h3, h4, h5⟩⟩
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr (Or.inl h2)⟩
        · exact ⟨h1, Or.inr (Or.inr ⟨h3, h4, Or.inl h5⟩)⟩
    have hbx : bef X x (l ++ [x]) = cnt X l := by
      rw [bef_append_not _ _ _ _ hx, bef_single]; simp
    simp only [cnt_append_single, B_append _ _ _ _ _ hx]
    by_cases hXx : X x = true
    · simp only [hXx, if_true, true_and]
      by_cases c1 : cnt X l < k - 1
      · have hc : st.1.card < k - 1 := by rw [ih2, if_pos (by omega)]; exact c1
        have hs : step k X Y Q st x = (insert x st.1, st.2) := by
          simp [step, hXx, hc]
        rw [hs]
        refine ⟨?_, ?_, ?_⟩
        · simp only; rw [ih1]; constructor
          · exact Or.inl
          · rintro (h | ⟨h, _⟩)
            · exact h
            · omega
        · rw [Finset.card_insert_of_notMem hxS, ih2, if_pos (by omega), if_pos (by omega)]
        · intro e
          rw [Finset.mem_insert, ih3]
          by_cases hex : e = x
          · subst hex
            simp only [true_or, List.mem_append, List.mem_singleton, or_true, true_and]
            unfold acc; rw [hbx]; exact iff_of_true trivial ⟨hXx, Or.inl c1⟩
          · have : e ∈ l ++ [x] ↔ e ∈ l := by simp [hex]
            rw [this]
            simp only [hex, false_or]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mpr h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mp h2⟩
      · by_cases c2 : cnt X l = k - 1
        · have hnB : ¬ B k X Y l := fun h => by have := hBc h; omega
          have hc : st.1.card = k - 1 := by rw [ih2, if_pos (by omega)]; exact c2
          have hf : st.2 = false := Bool.eq_false_iff.mpr (fun h => hnB (ih1.mp h))
          have hacc_x : acc k X Y Q (l ++ [x]) x ↔ ¬(Y x = true ∧ Q = false) := by
            unfold acc; rw [hbx]
            constructor
            · rintro ⟨_, h | ⟨_, h⟩ | ⟨h, _⟩⟩
              · omega
              · exact h
              · omega
            · intro h; exact ⟨hXx, Or.inr (Or.inl ⟨c2, h⟩)⟩
          have hmem_old : ∀ e, e ≠ x → (e ∈ st.1 ↔ e ∈ l ++ [x] ∧ acc k X Y Q (l ++ [x]) e) := by
            intro e hex
            rw [ih3]
            have : e ∈ l ++ [x] ↔ e ∈ l := by simp [hex]
            rw [this]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mpr h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mp h2⟩
          by_cases hY : Y x = true
          · by_cases hQ : Q = true
            · have hs : step k X Y Q st x = (insert x st.1, true) := by
                simp [step, hXx, hc, hf, hY, hQ]
              rw [hs]
              refine ⟨?_, ?_, ?_⟩
              · simp only [true_iff]; exact Or.inr ⟨c2, hY⟩
              · rw [Finset.card_insert_of_notMem hxS, hc, if_neg (by omega)]
                simp [hQ]; omega
              · intro e
                rw [Finset.mem_insert]
                by_cases hex : e = x
                · subst hex; simp only [true_or, true_iff]
                  exact ⟨by simp, hacc_x.mpr (by simp [hQ])⟩
                · simp only [hex, false_or]; exact hmem_old e hex
            · have hQf : Q = false := by simpa using hQ
              have hs : step k X Y Q st x = (st.1, true) := by
                simp [step, hXx, hc, hf, hY, hQf]
              rw [hs]
              refine ⟨?_, ?_, ?_⟩
              · simp only [true_iff]; exact Or.inr ⟨c2, hY⟩
              · rw [hc, if_neg (by omega), if_pos ⟨by omega, Or.inr ⟨c2, hY⟩, hQf⟩]
              · intro e
                by_cases hex : e = x
                · subst hex
                  simp only [hxS, false_iff, not_and]
                  intro _ h; exact hacc_x.mp h ⟨hY, hQf⟩
                · exact hmem_old e hex
          · have hYf : Y x = false := by simpa using hY
            have hs : step k X Y Q st x = (insert x st.1, st.2) := by
              simp [step, hXx, hc, hf, hYf]
            rw [hs]
            refine ⟨?_, ?_, ?_⟩
            · simp only; rw [hf]; simp [hnB, hYf]
            · rw [Finset.card_insert_of_notMem hxS, hc, if_neg (by omega)]
              rw [if_neg (by simp [hnB, hYf])]; omega
            · intro e
              rw [Finset.mem_insert]
              by_cases hex : e = x
              · subst hex; simp only [true_or, true_iff]
                exact ⟨by simp, hacc_x.mpr (by simp [hYf])⟩
              · simp only [hex, false_or]; exact hmem_old e hex
        · -- cnt X l ≥ k
          have hB' : (B k X Y l ∨ (cnt X l = k - 1 ∧ Y x = true)) ↔ B k X Y l := by
            constructor
            · rintro (h | ⟨h, _⟩)
              · exact h
              · omega
            · exact Or.inl
          simp only [hB']
          have hmem_old : ∀ e, e ≠ x → (e ∈ st.1 ↔ e ∈ l ++ [x] ∧ acc k X Y Q (l ++ [x]) e) := by
            intro e hex
            rw [ih3]
            have : e ∈ l ++ [x] ↔ e ∈ l := by simp [hex]
            rw [this]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mpr h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mp h2⟩
          by_cases c3 : cnt X l = k ∧ B k X Y l ∧ Q = false
          · obtain ⟨c3a, c3b, c3c⟩ := c3
            have hc : st.1.card = k - 1 := by
              rw [ih2, if_neg (by omega), if_pos ⟨c3a, c3b, c3c⟩]
            have hf : st.2 = true := ih1.mpr c3b
            have hs : step k X Y Q st x = (insert x st.1, st.2) := by
              simp [step, hXx, hc, hf]
            rw [hs]
            refine ⟨ih1, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hxS, hc, if_neg (by omega), if_neg (by omega)]
              omega
            · intro e
              rw [Finset.mem_insert]
              by_cases hex : e = x
              · subst hex; simp only [true_or, true_iff]
                refine ⟨by simp, hXx, Or.inr (Or.inr ⟨?_, c3c, ?_⟩)⟩
                · rw [hbx, c3a]
                · rw [B_append _ _ _ _ _ hx]; exact Or.inl c3b
              · simp only [hex, false_or]; exact hmem_old e hex
          · have hc : st.1.card = k := by
              rw [ih2, if_neg (by omega), if_neg c3]
            have hs : step k X Y Q st x = st := by
              simp only [step, hXx, if_true, hc]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            rw [hs]
            refine ⟨ih1, ?_, ?_⟩
            · rw [hc, if_neg (by omega)]
              rw [if_neg]; omega
            · intro e
              by_cases hex : e = x
              · subst hex
                simp only [hxS, false_iff, not_and]
                intro _
                unfold acc; rw [hbx]
                rintro ⟨_, h | ⟨h, _⟩ | ⟨h1, h2, h3⟩⟩
                · omega
                · omega
                · rw [B_append _ _ _ _ _ hx] at h3
                  rcases h3 with h3 | ⟨_, h3, _⟩
                  · exact c3 ⟨h1, h3, h2⟩
                  · omega
              · exact hmem_old e hex
    · have hXf : X x = false := by simpa using hXx
      have hs : step k X Y Q st x = st := by simp [step, hXf]
      rw [hs]
      simp only [hXf, Bool.false_eq_true, if_false, add_zero, false_and, or_false]
      refine ⟨ih1, ih2, ?_⟩
      intro e
      by_cases hex : e = x
      · subst hex
        simp only [hxS, false_iff, not_and]
        intro _ h; exact absurd h.1 (by simp [hXf])
      · rw [ih3]
        have : e ∈ l ++ [x] ↔ e ∈ l := by simp [hex]
        rw [this]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mpr h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, (hacc_old e h1).mp h2⟩

/-! ## Part 2: ranks along the arrival order -/

/-- The arrival list of Algorithm 4 under the permutation `σ`. -/
def L {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) := (List.finRange n).map σ

lemma L_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) : (L σ).Nodup :=
  (List.nodup_finRange n).map σ.injective

lemma mem_L {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n) : e ∈ L σ := by
  simp only [L, List.mem_map, List.mem_finRange, true_and]
  exact ⟨σ.symm e, by simp⟩

lemma L_toFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : (L σ).toFinset = Finset.univ := by
  ext e; simp [mem_L]

lemma L_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) : L (π * σ) = (L σ).map π := by
  simp only [L, List.map_map]; rfl

lemma run_eq {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) (X Y : Fin n → Bool) (Q : Bool) :
    run k σ X Y Q = ((L σ).foldl (step k X Y Q) (∅, false)).1 := by
  unfold run L; rw [List.foldl_map]

lemma mem_run {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) (X Y : Fin n → Bool)
    (Q : Bool) (i : Fin n) : i ∈ run k σ X Y Q ↔ acc k X Y Q (L σ) i := by
  rw [run_eq, (fold_inv k hk X Y Q _ (L_nodup σ)).2.2 i]
  simp [mem_L]

lemma cnt_eq_card {n : ℕ} (X : Fin n → Bool) (l : List (Fin n)) (hl : l.Nodup) :
    cnt X l = (l.toFinset.filter (fun a => X a = true)).card := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.mp hl).1
    simp only [cnt, List.toFinset_cons, Finset.filter_insert, ih (List.nodup_cons.mp hl).2]
    have ha' : a ∉ l.toFinset.filter (fun a => X a = true) := by simp [ha]
    by_cases hX : X a = true
    · simp [hX, Finset.card_insert_of_notMem ha']; omega
    · simp [hX]

lemma cnt_L {n : ℕ} (X : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    cnt X (L σ) = (Finset.univ.filter (fun a => X a = true)).card := by
  rw [cnt_eq_card X _ (L_nodup σ), L_toFinset]

/-- Exactly one active element sits at each rank below the number of active elements. -/
lemma sum_rank_list {n : ℕ} (X : Fin n → Bool) (r : ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    ∑ e ∈ l.toFinset, (if X e = true ∧ bef X e l = r then 1 else 0 : ℕ) =
      if r < cnt X l then 1 else 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [cnt]
  | append_singleton l x ih =>
    have hx : x ∉ l := by
      have := (List.nodup_append.mp hl).2.2
      intro h; exact this x h x (by simp) rfl
    have hl' : l.Nodup := (List.nodup_append.mp hl).1
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.union_comm, ← Finset.insert_eq, Finset.sum_insert (by simpa using hx)]
    have : ∑ e ∈ l.toFinset, (if X e = true ∧ bef X e (l ++ [x]) = r then 1 else 0 : ℕ) =
        ∑ e ∈ l.toFinset, (if X e = true ∧ bef X e l = r then 1 else 0 : ℕ) := by
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [bef_append_mem _ _ _ _ (List.mem_toFinset.mp he)]
    rw [this, ih hl', bef_append_not _ _ _ _ hx, bef_single, cnt_append_single]
    by_cases hX : X x = true
    · simp only [hX, true_and, add_zero, if_true]
      by_cases h1 : r < cnt X l
      · rw [if_neg (by omega), if_pos h1, if_pos (by omega)]
      · by_cases h2 : cnt X l = r
        · rw [if_pos h2, if_neg h1, if_pos (by omega)]
        · rw [if_neg h2, if_neg h1, if_neg (by omega)]
    · simp [hX]

/-- Rank of `e` among the active elements, in arrival order `σ`. -/
def rk {n : ℕ} (X : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (e : Fin n) : ℕ := bef X e (L σ)

/-- Number of active elements. -/
def M {n : ℕ} (X : Fin n → Bool) : ℕ := (Finset.univ.filter (fun a => X a = true)).card

lemma sum_rank_nat {n : ℕ} (X : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    ∑ e, (if X e = true ∧ rk X σ e = r then 1 else 0 : ℕ) = if r < M X then 1 else 0 := by
  have := sum_rank_list X r (L σ) (L_nodup σ)
  rw [L_toFinset, cnt_L] at this
  exact this

lemma sum_rank {n : ℕ} (X : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    ∑ e, (if X e = true ∧ rk X σ e = r then 1 else 0 : ℝ) = if r < M X then 1 else 0 := by
  have := congrArg (fun m : ℕ => (m : ℝ)) (sum_rank_nat X σ r)
  push_cast at this
  convert this using 2

lemma card_rank_le {n : ℕ} (X : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    (Finset.univ.filter (fun e => X e = true ∧ rk X σ e = r)).card ≤ 1 := by
  have := sum_rank_nat X σ r
  rw [Finset.sum_boole] at this
  simp only [Nat.cast_id] at this
  rw [this]; split_ifs <;> omega

lemma swap_pres {n : ℕ} (X : Fin n → Bool) {u v : Fin n} (h : X u = X v) (w : Fin n) :
    X (Equiv.swap u v w) = X w := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- Relabelling the elements by an activity-preserving permutation does not change rank sums. -/
lemma sum_sigma_relabel {n : ℕ} (X : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (hX : ∀ a, X (π a) = X a) (F : (Fin n → ℕ) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), F (fun e => rk X σ (π e)) =
      ∑ σ : Equiv.Perm (Fin n), F (fun e => rk X σ e) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft π)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  congr 1
  funext e
  simp only [rk, Equiv.coe_mulLeft, L_mul]
  exact bef_map X π π.injective hX e (L σ)

lemma card_perm_real (n : ℕ) :
    (∑ _σ : Equiv.Perm (Fin n), (1 : ℝ)) = (n.factorial : ℝ) := by
  simp [Finset.card_univ, Fintype.card_perm]

lemma M_pos {n : ℕ} (X : Fin n → Bool) {i : Fin n} (hi : X i = true) : 0 < M X := by
  unfold M
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- `Pr[rank i = r] = [r < M]/M`. -/
lemma count_single {n : ℕ} (X : Fin n → Bool) {i : Fin n} (hi : X i = true) (r : ℕ) :
    (M X : ℝ) * ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = r then 1 else 0 : ℝ) =
      (n.factorial : ℝ) * (if r < M X then 1 else 0) := by
  have hsym : ∀ e, X e = true → ∑ σ : Equiv.Perm (Fin n), (if rk X σ e = r then 1 else 0 : ℝ) =
      ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = r then 1 else 0 : ℝ) := by
    intro e he
    have := sum_sigma_relabel X (Equiv.swap i e) (swap_pres X (by rw [hi, he]))
      (fun f => if f i = r then (1 : ℝ) else 0)
    simpa using this
  have h1 : ∑ e, ∑ σ : Equiv.Perm (Fin n), (if X e = true ∧ rk X σ e = r then 1 else 0 : ℝ) =
      (M X : ℝ) * ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = r then 1 else 0 : ℝ) := by
    have : ∀ e, ∑ σ : Equiv.Perm (Fin n), (if X e = true ∧ rk X σ e = r then 1 else 0 : ℝ) =
        (if X e = true then 1 else 0) *
          ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = r then 1 else 0 : ℝ) := by
      intro e
      by_cases he : X e = true
      · rw [← hsym e he]; simp [he]
      · simp [he]
    rw [Finset.sum_congr rfl (fun e _ => this e), ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_boole]; rfl
  rw [← h1, Finset.sum_comm]
  simp_rw [sum_rank X _ r]
  rw [← card_perm_real n, Finset.sum_mul, one_mul]

/-- `Pr[rank i = k, rank j = k-1] = [k < M]/(M(M-1))` for distinct active `i, j`. -/
lemma count_pair {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (X : Fin n → Bool) {i j : Fin n}
    (hi : X i = true) (hj : X j = true) (hij : i ≠ j) :
    ((M X : ℝ) * ((M X : ℝ) - 1)) *
      ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0 : ℝ) =
      (n.factorial : ℝ) * (if k < M X then 1 else 0) := by
  set N := ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0 : ℝ)
  have hsym : ∀ a b, X a = true → X b = true → a ≠ b →
      ∑ σ : Equiv.Perm (Fin n), (if rk X σ a = k ∧ rk X σ b = k - 1 then 1 else 0 : ℝ) = N := by
    intro a b ha hb hab
    set j' := Equiv.swap i a j
    have hj' : X j' = true := by rw [swap_pres X (by rw [hi, ha]) j]; exact hj
    have hj'a : j' ≠ a := by
      intro h
      have : Equiv.swap i a j = Equiv.swap i a i := by rw [Equiv.swap_apply_left]; exact h
      exact hij (Equiv.injective _ this).symm
    let π : Equiv.Perm (Fin n) := Equiv.swap j' b * Equiv.swap i a
    have hπX : ∀ w, X (π w) = X w := by
      intro w
      simp only [π, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [swap_pres X (by rw [hj', hb]), swap_pres X (by rw [hi, ha])]
    have hπi : π i = a := by
      simp only [π, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hj'a.symm hab
    have hπj : π j = b := by
      simp only [π, Equiv.Perm.coe_mul, Function.comp_apply]
      exact Equiv.swap_apply_left _ _
    have := sum_sigma_relabel X π hπX
      (fun f => if f i = k ∧ f j = k - 1 then (1 : ℝ) else 0)
    simp only [hπi, hπj] at this
    exact this
  -- double count over ordered pairs of distinct active elements
  have hpt : ∀ σ : Equiv.Perm (Fin n), ∑ a, ∑ b,
      (if X a = true ∧ X b = true ∧ a ≠ b then
        (if rk X σ a = k ∧ rk X σ b = k - 1 then 1 else 0) else 0 : ℝ) =
      (if k < M X then 1 else 0) := by
    intro σ
    have e1 : ∀ a b, (if X a = true ∧ X b = true ∧ a ≠ b then
        (if rk X σ a = k ∧ rk X σ b = k - 1 then 1 else 0) else 0 : ℝ) =
        (if X a = true ∧ rk X σ a = k then 1 else 0) *
          (if X b = true ∧ rk X σ b = k - 1 then 1 else 0) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        rw [if_neg (by tauto)]
        by_cases h : X a = true ∧ rk X σ a = k
        · rw [if_pos h, if_neg (by omega)]; simp
        · rw [if_neg h]; simp
      · by_cases ha : X a = true <;> by_cases hb : X b = true <;> simp [ha, hb, hab]
        by_cases h1 : rk X σ a = k <;> by_cases h2 : rk X σ b = k - 1 <;> simp [h1, h2]
    simp_rw [e1, ← Finset.mul_sum, ← Finset.sum_mul, sum_rank]
    split_ifs <;> first | (exfalso; omega) | simp
  have hcnt : ∑ a : Fin n, ∑ b : Fin n,
      (if X a = true ∧ X b = true ∧ a ≠ b then 1 else 0 : ℝ) = (M X : ℝ) * ((M X : ℝ) - 1) := by
    have : ∀ a : Fin n, ∑ b : Fin n, (if X a = true ∧ X b = true ∧ a ≠ b then 1 else 0 : ℝ) =
        (if X a = true then 1 else 0) * ((M X : ℝ) - 1) := by
      intro a
      by_cases ha : X a = true
      · simp only [ha, true_and, if_true, one_mul]
        rw [Finset.sum_boole]
        have : (Finset.univ.filter (fun b => X b = true ∧ a ≠ b)) =
            (Finset.univ.filter (fun b => X b = true)).erase a := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 h.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, fun h => h1 h.symm⟩⟩
        rw [this, Finset.card_erase_of_mem (by simp [ha])]
        have hM := M_pos X ha
        unfold M at hM ⊢
        rw [Nat.cast_sub (by omega)]; simp
      · simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.sum_mul, Finset.sum_boole]
    rfl
  have key : ∑ σ : Equiv.Perm (Fin n), ∑ a, ∑ b,
      (if X a = true ∧ X b = true ∧ a ≠ b then
        (if rk X σ a = k ∧ rk X σ b = k - 1 then 1 else 0) else 0 : ℝ) =
      ((M X : ℝ) * ((M X : ℝ) - 1)) * N := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
    rw [← hcnt, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : X a = true ∧ X b = true ∧ a ≠ b
    · simp only [if_pos h, one_mul]
      exact hsym a b h.1 h.2.1 h.2.2
    · simp [h]
  rw [← key]
  simp_rw [hpt]
  rw [← card_perm_real n, Finset.sum_mul, one_mul]

lemma M_ge_two {n : ℕ} (X : Fin n → Bool) {i j : Fin n} (hi : X i = true) (hj : X j = true)
    (hij : i ≠ j) : 2 ≤ M X := by
  unfold M
  exact Finset.one_lt_card.mpr ⟨i, by simp [hi], j, by simp [hj], hij⟩

lemma count_single' {n : ℕ} (X : Fin n → Bool) {i : Fin n} (hi : X i = true) (r : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = r then 1 else 0 : ℝ) =
      (n.factorial : ℝ) * (if r < M X then 1 else 0) / (M X : ℝ) := by
  have hM : (M X : ℝ) ≠ 0 := by exact_mod_cast (M_pos X hi).ne'
  rw [eq_div_iff hM, mul_comm, count_single X hi r]

lemma count_pair' {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (X : Fin n → Bool) {i j : Fin n}
    (hi : X i = true) (hj : X j = true) (hij : i ≠ j) :
    ∑ σ : Equiv.Perm (Fin n), (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0 : ℝ) =
      (n.factorial : ℝ) * (if k < M X then 1 else 0) / ((M X : ℝ) * ((M X : ℝ) - 1)) := by
  have h2 := M_ge_two X hi hj hij
  have h2' : (2 : ℝ) ≤ (M X : ℝ) := by exact_mod_cast h2
  have hM : (M X : ℝ) * ((M X : ℝ) - 1) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  rw [eq_div_iff hM, mul_comm, count_pair k hk X hi hj hij]

/-! ## Part 3: the σ-average for fixed activations, samples and coin -/

section Cl
open Classical

lemma pick {n : ℕ} (k : ℕ) (X Y : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : rk X σ i ≠ k - 1) :
    ∑ j ∈ Finset.univ.erase i, (if X j = true then 1 else 0 : ℝ) * (if Y j = true then 1 else 0) *
      (if rk X σ j = k - 1 then 1 else 0) = if B k X Y (L σ) then 1 else 0 := by
  have e : ∀ j, (if X j = true then 1 else 0 : ℝ) * (if Y j = true then 1 else 0) *
      (if rk X σ j = k - 1 then 1 else 0) =
      if (X j = true ∧ rk X σ j = k - 1) ∧ Y j = true then 1 else 0 := by
    intro j
    by_cases h1 : X j = true <;> by_cases h2 : Y j = true <;>
      by_cases h3 : rk X σ j = k - 1 <;> simp [h1, h2, h3]
  simp_rw [e]
  rw [Finset.sum_boole]
  set S := (Finset.univ.erase i).filter (fun j => (X j = true ∧ rk X σ j = k - 1) ∧ Y j = true)
  have hle : S.card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (card_rank_le X σ (k - 1))
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ] at hj
    simp [hj.2.1.1, hj.2.1.2]
  have hB : B k X Y (L σ) ↔ S.Nonempty := by
    constructor
    · rintro ⟨j, _, h1, h2, h3⟩
      refine ⟨j, ?_⟩
      have hji : j ≠ i := by rintro rfl; exact hi h2
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
      exact ⟨⟨hji, trivial⟩, ⟨h1, h2⟩, h3⟩
    · rintro ⟨j, hj⟩
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ] at hj
      exact ⟨j, mem_L σ j, hj.2.1.1, hj.2.1.2, hj.2.2⟩
  by_cases h : B k X Y (L σ)
  · rw [if_pos h]
    have := Finset.card_pos.mpr (hB.mp h)
    have : S.card = 1 := by omega
    simp [this]
  · rw [if_neg h]
    have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h' => h (hB.mpr h'))
    simp [this]

lemma ind_decomp {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (X Y : Fin n → Bool) (Q : Bool)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (hXi : X i = true) :
    (if acc k X Y Q (L σ) i then (1 : ℝ) else 0) =
      (if rk X σ i < k - 1 then 1 else 0) +
      (if rk X σ i = k - 1 then 1 else 0) * (1 - (if Y i = true ∧ Q = false then 1 else 0)) +
      (if Q = false then 1 else 0) * ∑ j ∈ Finset.univ.erase i,
        (if X j = true then 1 else 0) * (if Y j = true then 1 else 0) *
          (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0) := by
  have hacc : acc k X Y Q (L σ) i ↔ (rk X σ i < k - 1 ∨ (rk X σ i = k - 1 ∧
      ¬(Y i = true ∧ Q = false)) ∨ (rk X σ i = k ∧ Q = false ∧ B k X Y (L σ))) := by
    unfold acc rk; simp [hXi]
  by_cases h1 : rk X σ i < k - 1
  · rw [if_pos (hacc.mpr (Or.inl h1)), if_pos h1, if_neg (by omega)]
    have : ∀ j, (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0 : ℝ) = 0 := by
      intro j; rw [if_neg (by omega)]
    simp [this]
  · by_cases h2 : rk X σ i = k - 1
    · have : ∀ j, (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0 : ℝ) = 0 := by
        intro j; rw [if_neg (by omega)]
      simp only [this, mul_zero, Finset.sum_const_zero, add_zero, if_neg h1, if_pos h2, zero_add,
        one_mul]
      by_cases h3 : Y i = true ∧ Q = false
      · rw [if_pos h3, if_neg]; · simp
        intro h; rcases hacc.mp h with h | ⟨_, h⟩ | ⟨h, _⟩
        · exact h1 h
        · exact h h3
        · omega
      · rw [if_neg h3, if_pos (hacc.mpr (Or.inr (Or.inl ⟨h2, h3⟩)))]; simp
    · simp only [if_neg h1, if_neg h2, zero_mul, zero_add]
      by_cases h3 : rk X σ i = k
      · have e : ∀ j, (if X j = true then 1 else 0 : ℝ) * (if Y j = true then 1 else 0) *
            (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0) =
            (if X j = true then 1 else 0 : ℝ) * (if Y j = true then 1 else 0) *
            (if rk X σ j = k - 1 then 1 else 0) := by
          intro j; simp [h3]
        simp_rw [e]
        rw [pick k X Y σ i (by omega)]
        by_cases hQ : Q = false
        · rw [if_pos hQ, one_mul]
          by_cases hb : B k X Y (L σ)
          · rw [if_pos hb, if_pos (hacc.mpr (Or.inr (Or.inr ⟨h3, hQ, hb⟩)))]
          · rw [if_neg hb, if_neg]
            intro h; rcases hacc.mp h with h | ⟨h, _⟩ | ⟨_, _, h⟩
            · exact h1 h
            · exact h2 h
            · exact hb h
        · rw [if_neg hQ, zero_mul, if_neg]
          intro h; rcases hacc.mp h with h | ⟨h, _⟩ | ⟨_, h, _⟩
          · exact h1 h
          · exact h2 h
          · exact hQ h
      · have : ∀ j, (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0 : ℝ) = 0 := by
          intro j; rw [if_neg (by omega)]
        simp only [this, mul_zero, Finset.sum_const_zero]
        rw [if_neg]
        intro h; rcases hacc.mp h with h | ⟨h, _⟩ | ⟨h, _, _⟩
        · exact h1 h
        · exact h2 h
        · exact h3 h

/-- Average over σ of the acceptance indicator, for fixed `X` (with `X i`), `Y`, `Q`. -/
lemma sigma_sum {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (X Y : Fin n → Bool) (Q : Bool) (i : Fin n)
    (hXi : X i = true) :
    ∑ σ : Equiv.Perm (Fin n), (if i ∈ run k σ X Y Q ∧ X i = true then (1 : ℝ) else 0) =
      (n.factorial : ℝ) * (
        (∑ r ∈ Finset.range (k - 1), (if r < M X then 1 else 0 : ℝ)) / (M X : ℝ) +
        ((if k - 1 < M X then 1 else 0) / (M X : ℝ)) *
          (1 - (if Y i = true ∧ Q = false then 1 else 0)) +
        (if Q = false then 1 else 0) * ∑ j ∈ Finset.univ.erase i,
          (if X j = true then 1 else 0) * (if Y j = true then 1 else 0) *
            ((if k < M X then 1 else 0) / ((M X : ℝ) * ((M X : ℝ) - 1)))) := by
  have e0 : ∀ σ : Equiv.Perm (Fin n), (if i ∈ run k σ X Y Q ∧ X i = true then (1 : ℝ) else 0) =
      (if acc k X Y Q (L σ) i then (1 : ℝ) else 0) := by
    intro σ; simp [mem_run k hk, hXi]
  simp_rw [e0, ind_decomp k hk X Y Q _ i hXi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have t1 : ∑ σ : Equiv.Perm (Fin n), (if rk X σ i < k - 1 then 1 else 0 : ℝ) =
      ∑ r ∈ Finset.range (k - 1), (n.factorial : ℝ) * (if r < M X then 1 else 0) / (M X : ℝ) := by
    have : ∀ σ : Equiv.Perm (Fin n), (if rk X σ i < k - 1 then 1 else 0 : ℝ) =
        ∑ r ∈ Finset.range (k - 1), (if rk X σ i = r then 1 else 0 : ℝ) := by
      intro σ
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    simp_rw [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r _ => count_single' X hXi r)
  have t3 : ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Finset.univ.erase i,
      (if X j = true then 1 else 0 : ℝ) * (if Y j = true then 1 else 0) *
        (if rk X σ i = k ∧ rk X σ j = k - 1 then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, (if X j = true then 1 else 0 : ℝ) *
        (if Y j = true then 1 else 0) *
        ((n.factorial : ℝ) * (if k < M X then 1 else 0) / ((M X : ℝ) * ((M X : ℝ) - 1))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [← Finset.mul_sum]
    by_cases hXj : X j = true
    · rw [count_pair' k hk X hXi hXj (Finset.ne_of_mem_erase hj).symm]
    · simp [hXj]
  rw [t1, t3, count_single' X hXi, mul_add, mul_add]
  congr 1
  · congr 1
    · rw [← Finset.sum_div, ← Finset.mul_sum]; ring
    · ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

end Cl

/-! ## Part 4: helpers from the sibling proof `first_correction` -/

lemma AR_eq_one {k d : ℕ} (h : d + 1 ≤ k) : StaticProphetSec.AR k d = 1 := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have : (d : ℝ) + 1 ≤ k := by exact_mod_cast h
  exact min_eq_left ((one_le_div hd).mpr this)

lemma AR_eq_div {k d : ℕ} (h : k ≤ d + 1) :
    StaticProphetSec.AR k d = (k : ℝ) / ((d : ℝ) + 1) := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast h
  exact min_eq_right ((div_le_one hd).mpr this)

/-- Pointwise identity behind the first equality. -/
lemma activationE_smul {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    activationE p (fun X => c * f X) = c * activationE p f := by
  unfold activationE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

lemma activationE_sub {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    activationE p (fun X => f X - g X) = activationE p f - activationE p g := by
  unfold activationE
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

lemma activationE_sum {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n))
    (f : Fin n → (Fin n → Bool) → ℝ) :
    activationE p (fun X => ∑ j ∈ s, f j X) = ∑ j ∈ s, activationE p (f j) := by
  unfold activationE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [Finset.mul_sum]

/-- Coordinate factor of the product weight. -/
noncomputable def cf {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Bool) (m : Fin n) : ℝ :=
  if X m = true then p m else 1 - p m

lemma weight_prod {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Bool) :
    activationWeight p X = ∏ m, cf p X m := by
  unfold activationWeight CommitteeVoting.SingleVoter.pbWeight cf
  rw [Finset.prod_ite]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext m; simp

/-- Flip coordinate `j`. -/
def flip {n : ℕ} (j : Fin n) (X : Fin n → Bool) : Fin n → Bool :=
  Function.update X j (!X j)

lemma flip_flip {n : ℕ} (j : Fin n) (X : Fin n → Bool) : flip j (flip j X) = X := by
  unfold flip
  funext m
  by_cases h : m = j
  · subst h; simp
  · simp [Function.update_of_ne h]

def flipEquiv {n : ℕ} (j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flip j
  invFun := flip j
  left_inv := flip_flip j
  right_inv := flip_flip j

lemma flip_apply_self {n : ℕ} (j : Fin n) (X : Fin n → Bool) : flip j X j = !X j := by
  simp [flip]

lemma flip_apply_ne {n : ℕ} (j : Fin n) (X : Fin n → Bool) {m : Fin n} (h : m ≠ j) :
    flip j X m = X m := by
  simp [flip, Function.update_of_ne h]

/-- Rest-of-product, independent of coordinate `j`. -/
noncomputable def rest {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) : ℝ :=
  ∏ m ∈ Finset.univ.erase j, cf p X m

lemma rest_flip {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) :
    rest p j (flip j X) = rest p j X := by
  unfold rest
  refine Finset.prod_congr rfl (fun m hm => ?_)
  unfold cf
  rw [flip_apply_ne j X (Finset.ne_of_mem_erase hm)]

lemma weight_split {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) :
    activationWeight p X = cf p X j * rest p j X := by
  rw [weight_prod, rest, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

/-- Key independence identity: if `g` does not depend on coordinate `j`, then
`p_j E[g] = E[1[X_j] g]`. -/
lemma indep {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ X, g (flip j X) = g X) :
    p j * activationE p g = activationE p (fun X => (if X j = true then 1 else 0) * g X) := by
  unfold activationE
  -- sums over X_j = false transfer to X_j = true via the flip
  have hswap : ∑ X : Fin n → Bool, (if X j = true then 0 else 1) * (rest p j X * g X) =
      ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [← (flipEquiv j).sum_comp]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    simp only [flipEquiv, Equiv.coe_fn_mk, rest_flip, hg, flip_apply_self]
    cases X j <;> simp
  have hL : ∑ X : Fin n → Bool, activationWeight p X * g X =
      ∑ X : Fin n → Bool, (if X j = true then p j else 0) * (rest p j X * g X) +
      ∑ X : Fin n → Bool, (if X j = true then 0 else 1 - p j) * (rest p j X * g X) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [weight_split p j X]; unfold cf
    split_ifs <;> ring
  have hL2 : ∑ X : Fin n → Bool, (if X j = true then 0 else 1 - p j) * (rest p j X * g X) =
      (1 - p j) * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [← hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    split_ifs <;> ring
  have hL1 : ∑ X : Fin n → Bool, (if X j = true then p j else 0) * (rest p j X * g X) =
      p j * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    split_ifs <;> ring
  have hR : ∑ X : Fin n → Bool, activationWeight p X * ((if X j = true then 1 else 0) * g X) =
      p j * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [weight_split p j X]; unfold cf
    split_ifs <;> ring
  rw [hL, hL1, hL2, hR]
  ring


lemma activationE_add {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    activationE p (fun X => f X + g X) = activationE p f + activationE p g := by
  unfold activationE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

lemma EY_one {n : ℕ} (p : Fin n → ℝ) : ∑ Y : Fin n → Bool, activationWeight p Y = 1 := by
  simp_rw [weight_prod]
  have := Fintype.prod_sum (fun (m : Fin n) (b : Bool) => if b = true then p m else 1 - p m)
  unfold cf
  rw [← this]
  simp

lemma EY_coord {n : ℕ} (p : Fin n → ℝ) (j : Fin n) :
    ∑ Y : Fin n → Bool, activationWeight p Y * (if Y j = true then 1 else 0) = p j := by
  have := indep p j (fun _ => 1) (fun _ => rfl)
  unfold activationE at this
  simp only [mul_one, EY_one] at this
  rw [← this]

lemma EY_affine {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (a b : ℝ) (d : Fin n → ℝ)
    (s : Finset (Fin n)) :
    ∑ Y : Fin n → Bool, activationWeight p Y * (a + b * (if Y i = true then 1 else 0) +
      ∑ j ∈ s, d j * (if Y j = true then 1 else 0)) =
      a + b * p i + ∑ j ∈ s, d j * p j := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [← Finset.sum_mul, EY_one, one_mul]
    · simp_rw [mul_left_comm _ b]
      rw [← Finset.mul_sum, EY_coord]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp_rw [mul_left_comm _ (d j)]
    rw [← Finset.mul_sum, EY_coord]

lemma M_eq {n : ℕ} (X : Fin n → Bool) {i : Fin n} (hi : X i = true) :
    M X = otherCount X i + 1 := by
  have h1 := M_pos X hi
  unfold M otherCount at *
  rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hi])]
  omega

lemma otherCount_flip {n : ℕ} (X : Fin n → Bool) (i : Fin n) :
    otherCount (flip i X) i = otherCount X i := by
  unfold otherCount
  congr 1
  refine Finset.filter_congr (fun m hm => ?_)
  rw [flip_apply_ne i X (Finset.ne_of_mem_erase hm)]

/-- The pointwise integrand of the right-hand side of equation (4). -/
noncomputable def G {n : ℕ} (k : ℕ) (p : Fin n → ℝ) (i : Fin n) (X : Fin n → Bool) : ℝ :=
  StaticProphetSec.AR k (otherCount X i) -
    ((k : ℝ) * p i / (2 * (k : ℝ) + 1)) *
      (if k - 1 ≤ otherCount X i then 1 / ((otherCount X i : ℝ) + 1) else 0) +
    ((k : ℝ) / (2 * (k : ℝ) + 1)) *
      ∑ j ∈ Finset.univ.erase i, p j *
        ((if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
          ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1)))

lemma G_flip {n : ℕ} (k : ℕ) (p : Fin n → ℝ) (i : Fin n) (X : Fin n → Bool) :
    G k p i (flip i X) = G k p i X := by
  unfold G
  rw [otherCount_flip]
  congr 2
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [flip_apply_ne i X (Finset.ne_of_mem_erase hj)]

lemma alpha_beta (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range (k - 1), (if r < m then 1 else 0 : ℝ)) / (m : ℝ) +
      (if k - 1 < m then 1 else 0) / (m : ℝ) = StaticProphetSec.AR k (m - 1) := by
  rw [← add_div]
  have e : ∑ r ∈ Finset.range (k - 1), (if r < m then 1 else 0 : ℝ) +
      (if k - 1 < m then 1 else 0) = ∑ r ∈ Finset.range k, (if r < m then 1 else 0 : ℝ) := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
  rw [e, Finset.sum_boole]
  have e2 : (Finset.range k).filter (fun r => r < m) = Finset.range (min k m) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e2, Finset.card_range]
  have hm' : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm]; simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : k ≤ m
  · rw [AR_eq_div (by omega), hm', min_eq_left h]
  · rw [AR_eq_one (by omega), min_eq_right (by omega)]
    exact div_self hmpos.ne'

lemma coinBias_compl (k : ℕ) : 1 - coinBias k = (k : ℝ) / (2 * (k : ℝ) + 1) := by
  unfold coinBias
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

section Cl2
open Classical

/-- For fixed activations with `X i`, averaging over σ, Q and Y gives `G`. -/
lemma inner_eq {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ) (i : Fin n)
    (X : Fin n → Bool) (hXi : X i = true) :
    ∑ Y : Fin n → Bool, ∑ Q : Bool, ∑ σ : Equiv.Perm (Fin n),
      weight k p (X, Y, Q, σ) * (if i ∈ run k σ X Y Q ∧ X i = true then (1 : ℝ) else 0) =
      activationWeight p X * G k p i X := by
  set m := M X with hm
  set α : ℝ := (∑ r ∈ Finset.range (k - 1), (if r < m then 1 else 0 : ℝ)) / (m : ℝ)
  set β : ℝ := (if k - 1 < m then 1 else 0) / (m : ℝ)
  set γ : ℝ := (if k < m then 1 else 0) / ((m : ℝ) * ((m : ℝ) - 1))
  set κ : ℝ := (k : ℝ) / (2 * (k : ℝ) + 1)
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hQσ : ∀ Y : Fin n → Bool, ∑ Q : Bool, ∑ σ : Equiv.Perm (Fin n),
      weight k p (X, Y, Q, σ) * (if i ∈ run k σ X Y Q ∧ X i = true then (1 : ℝ) else 0) =
      activationWeight p X * (activationWeight p Y * ((α + β) + (-(κ * β)) *
        (if Y i = true then 1 else 0) + ∑ j ∈ Finset.univ.erase i,
          (κ * (if X j = true then 1 else 0) * γ) * (if Y j = true then 1 else 0))) := by
    intro Y
    have hσ : ∀ Q : Bool, ∑ σ : Equiv.Perm (Fin n),
        weight k p (X, Y, Q, σ) * (if i ∈ run k σ X Y Q ∧ X i = true then (1 : ℝ) else 0) =
        activationWeight p X * activationWeight p Y *
          (if Q = true then coinBias k else 1 - coinBias k) *
          (α + β * (1 - (if Y i = true ∧ Q = false then 1 else 0)) +
            (if Q = false then 1 else 0) * ∑ j ∈ Finset.univ.erase i,
              (if X j = true then 1 else 0) * (if Y j = true then 1 else 0) * γ) := by
      intro Q
      have e : ∀ σ : Equiv.Perm (Fin n), weight k p (X, Y, Q, σ) *
          (if i ∈ run k σ X Y Q ∧ X i = true then (1 : ℝ) else 0) =
          (activationWeight p X * activationWeight p Y *
            (if Q = true then coinBias k else 1 - coinBias k) / (n.factorial : ℝ)) *
          (if i ∈ run k σ X Y Q ∧ X i = true then (1 : ℝ) else 0) := fun σ => rfl
      rw [Finset.sum_congr rfl (fun σ _ => e σ), ← Finset.mul_sum, sigma_sum k hk X Y Q i hXi]
      have hc : ∀ c T : ℝ, c / (n.factorial : ℝ) * ((n.factorial : ℝ) * T) = c * T := by
        intro c T; field_simp
      exact hc _ _
    rw [Fintype.sum_bool, hσ, hσ]
    simp only [if_true, Bool.true_eq_false, Bool.false_eq_true, if_false, and_false, sub_zero,
      mul_one, zero_mul, add_zero, and_true, one_mul]
    rw [show κ = 1 - coinBias k from (coinBias_compl k).symm]
    have hsum : ∑ j ∈ Finset.univ.erase i, ((1 - coinBias k) * (if X j = true then 1 else 0) * γ) *
        (if Y j = true then 1 else 0) = (1 - coinBias k) * ∑ j ∈ Finset.univ.erase i,
          (if X j = true then 1 else 0) * (if Y j = true then 1 else 0) * γ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hsum]
    ring
  simp_rw [hQσ]
  rw [← Finset.mul_sum, EY_affine]
  congr 1
  have hmeq : m = otherCount X i + 1 := M_eq X hXi
  have hab : α + β = StaticProphetSec.AR k (m - 1) := alpha_beta k m hk (by omega)
  rw [hmeq, Nat.add_sub_cancel] at hab
  have hs : ((otherCount X i + 1 : ℕ) : ℝ) = (otherCount X i : ℝ) + 1 := by push_cast; ring
  have hB : -(κ * β) * p i = -(((k : ℝ) * p i / (2 * (k : ℝ) + 1)) *
      (if k - 1 ≤ otherCount X i then 1 / ((otherCount X i : ℝ) + 1) else 0)) := by
    simp only [β, κ]
    rw [hmeq, hs]
    by_cases h : k - 1 ≤ otherCount X i
    · rw [if_pos (by omega), if_pos h]; ring
    · rw [if_neg (by omega), if_neg h]; ring
  have hC : ∑ j ∈ Finset.univ.erase i, (κ * (if X j = true then 1 else 0) * γ) * p j =
      ((k : ℝ) / (2 * (k : ℝ) + 1)) * ∑ j ∈ Finset.univ.erase i, p j *
        ((if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
          ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [γ, κ]
    rw [hmeq, hs]
    by_cases hX : X j = true <;> by_cases h : k ≤ otherCount X i
    · simp only [hX, h, true_and, if_true, show k < otherCount X i + 1 by omega]; ring
    · simp [hX, h, show ¬ (k < otherCount X i + 1) by omega]
    · simp [hX]
    · simp [hX]
  unfold G
  rw [hab, hB, hC]
  ring

end Cl2

end Sol_SCRS_eq_4

open SampleCRS.AlmostGreedy in
theorem solution (n k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, p j = (k : ℝ))
    (i : Fin n) (hi : 0 < p i) :
    conditionalAcceptance k p i =
      activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) -
      ((k : ℝ) * p i / (2 * (k : ℝ) + 1)) *
        activationE p (fun X => if k - 1 ≤ otherCount X i then
          1 / ((otherCount X i : ℝ) + 1) else 0) +
      ((k : ℝ) / (2 * (k : ℝ) + 1)) *
        ∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
          (if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
            ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1))) := by
  open Sol_SCRS_eq_4 in
  have hnum : ∑ ω : Outcome n, weight k p ω *
      (if i ∈ run k ω.2.2.2 ω.1 ω.2.1 ω.2.2.1 ∧ ω.1 i = true then 1 else 0) =
      activationE p (fun X => (if X i = true then 1 else 0) * G k p i X) := by
    unfold activationE
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    by_cases hXi : X i = true
    · rw [inner_eq k hk p i X hXi]; simp [hXi]
    · simp [hXi]
  open Sol_SCRS_eq_4 in
  have hE : activationE p (fun X => (if X i = true then 1 else 0) * G k p i X) =
      p i * activationE p (G k p i) := (indep p i (G k p i) (G_flip k p i)).symm
  open Sol_SCRS_eq_4 in
  have hG : activationE p (G k p i) =
      activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) -
      ((k : ℝ) * p i / (2 * (k : ℝ) + 1)) *
        activationE p (fun X => if k - 1 ≤ otherCount X i then
          1 / ((otherCount X i : ℝ) + 1) else 0) +
      ((k : ℝ) / (2 * (k : ℝ) + 1)) *
        ∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
          (if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
            ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1))) := by
    unfold G
    rw [activationE_add, activationE_sub, activationE_smul, activationE_smul, activationE_sum]
    congr 2
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [activationE_smul]
  unfold conditionalAcceptance
  rw [hnum, hE, hG, mul_div_cancel_left₀ _ hi.ne']
