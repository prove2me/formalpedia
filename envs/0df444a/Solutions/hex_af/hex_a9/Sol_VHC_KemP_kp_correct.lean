-- Prove2me | solution 1 for VHC.KemP.kp_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:14:52.112936+00:00
-- url     : https://prove2.me/submissions/c46c8e13-7d4f-4607-81ab-de164981c907

import Definitions.hex_a9.hex_b5.Def_VHC_KemPCCAV

/-! McGarvey elections: Kemeny score = constant + 2 · (number of backward arcs). -/

namespace VHC.Kem

/-- For a duplicate-free list, `Prefers` is the pair-sublist relation. -/
lemma prefers_iff {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (hab : a ≠ b) :
    Prefers l a b ↔ [a, b].Sublist l := by
  induction l with
  | nil => simp [Prefers]
  | cons c t ih =>
    rw [List.nodup_cons] at hl
    by_cases hca : c = a
    · subst hca
      have : ¬ [c, b].Sublist t := fun h => hl.1 (h.subset (by simp))
      simp only [Prefers, List.mem_cons, true_or, List.idxOf_cons_self, true_and]
      constructor
      · rintro ⟨hb, h⟩
        rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact List.cons_sublist_cons.2 (List.singleton_sublist.2 hb)
      · intro h
        refine ⟨?_, ?_⟩
        · rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
          · exact Or.inr (h.subset (by simp))
          · simp at hr; obtain ⟨-, rfl⟩ := hr; exact Or.inr (h.subset (by simp))
        · rw [List.idxOf_cons_ne t hab]; exact Nat.succ_pos _
    · by_cases hcb : c = b
      · subst hcb
        simp only [Prefers, List.idxOf_cons_self, Nat.not_lt_zero, and_false, false_iff]
        intro h
        rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
        · exact hl.1 (h.subset (by simp))
        · simp at hr; exact hab hr.1
      · simp only [Prefers, List.mem_cons, List.idxOf_cons_ne _ hca, List.idxOf_cons_ne _ hcb,
          Nat.succ_lt_succ_iff]
        rw [List.sublist_cons_iff]
        constructor
        · rintro ⟨ha, hb, h⟩
          refine Or.inl ((ih hl.2).1 ⟨ha.resolve_left (Ne.symm hca), hb.resolve_left (Ne.symm hcb), h⟩)
        · rintro (h | ⟨r, hr, h⟩)
          · obtain ⟨ha, hb, h⟩ := (ih hl.2).2 h
            exact ⟨Or.inr ha, Or.inr hb, h⟩
          · simp at hr; exact absurd hr.1 (Ne.symm hca)

/-- Sum over the ordered pairs `(a, b)` of a list with `a` before `b`. -/
def psum (φ : ℕ → ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | a :: t => (t.map (φ a)).sum + psum φ t

lemma psum_add (φ ψ : ℕ → ℕ → ℤ) (r : List ℕ) :
    psum (fun a b => φ a b + ψ a b) r = psum φ r + psum ψ r := by
  induction r with
  | nil => simp [psum]
  | cons a t ih => simp only [psum, List.sum_map_add, ih]; ring

lemma psum_zero (r : List ℕ) : psum (fun _ _ => 0) r = 0 := by
  induction r with
  | nil => simp [psum]
  | cons a t ih => simp [psum, ih]

lemma psum_list_sum {ι : Type} (A : List ι) (φ : ι → ℕ → ℕ → ℤ) (r : List ℕ) :
    psum (fun a b => (A.map fun e => φ e a b).sum) r = (A.map fun e => psum (φ e) r).sum := by
  induction A with
  | nil => simpa using psum_zero r
  | cons e A ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [psum_add, ih]

lemma psum_congr {φ ψ : ℕ → ℕ → ℤ} {r : List ℕ} (hr : r.Nodup)
    (h : ∀ a ∈ r, ∀ b ∈ r, a ≠ b → φ a b = ψ a b) : psum φ r = psum ψ r := by
  induction r with
  | nil => rfl
  | cons c t ih =>
    rw [List.nodup_cons] at hr
    simp only [psum]
    congr 1
    · congr 1
      refine List.map_congr_left fun b hb => h c (by simp) b (by simp [hb]) ?_
      rintro rfl; exact hr.1 hb
    · exact ih hr.2 fun a ha b hb hab => h a (by simp [ha]) b (by simp [hb]) hab

/-- The indicator pair sum of a single ordered pair `(x, y)`: `1` iff `x` comes before `y`. -/
lemma psum_ind {r : List ℕ} (hr : r.Nodup) (x y : ℕ) (hxy : x ≠ y) :
    psum (fun a b => if a = x ∧ b = y then 1 else 0) r = if [x, y].Sublist r then 1 else 0 := by
  induction r with
  | nil => simp [psum]
  | cons c t ih =>
    rw [List.nodup_cons] at hr
    simp only [psum, ih hr.2]
    by_cases hcx : c = x
    · subst hcx
      have hs : (t.map fun b => if c = c ∧ b = y then (1 : ℤ) else 0).sum = if y ∈ t then 1 else 0 := by
        simp only [true_and]
        clear ih
        induction t with
        | nil => simp
        | cons d t ih2 =>
          rw [List.nodup_cons] at hr
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          rw [ih2 ⟨fun h => hr.1 (by simp [h]), hr.2.2⟩]
          by_cases hd : d = y
          · subst hd; simp [hr.2.1]
          · simp [hd, Ne.symm hd]
      have h2 : ¬ [c, y].Sublist t := fun h => hr.1 (h.subset (by simp))
      rw [hs, if_neg h2]
      simp only [List.cons_sublist_cons, List.singleton_sublist]
      split_ifs <;> simp
    · have hs : (t.map fun b => if c = x ∧ b = y then (1 : ℤ) else 0).sum = 0 := by simp [hcx]
      rw [hs, zero_add]
      congr 1
      apply propext
      rw [List.sublist_cons_iff]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨r, hr', h⟩)
        · exact h
        · simp at hr'; exact absurd hr'.1.symm hcx

lemma psum_one_eq {r r' : List ℕ} (h : r.length = r'.length) :
    psum (fun _ _ => 1) r = psum (fun _ _ => 1) r' := by
  induction r generalizing r' with
  | nil => cases r' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t ih => cases r' with
    | nil => simp at h
    | cons a' t' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [psum, List.map_const', List.sum_replicate, ih h, h]


/-! ### Positions in duplicate-free lists -/

lemma prefers_asymm {l : List ℕ} {a b : ℕ} (h : Prefers l a b) : ¬ Prefers l b a :=
  fun h' => lt_asymm h.2.2 h'.2.2

lemma prefers_total {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    Prefers l a b ∨ Prefers l b a := by
  rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with h | h | h
  · exact Or.inl ⟨ha, hb, h⟩
  · exact absurd ((List.idxOf_inj ha).1 h) hab
  · exact Or.inr ⟨hb, ha, h⟩

lemma prefers_reverse {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (hab : a ≠ b) :
    Prefers l.reverse a b ↔ Prefers l b a := by
  rw [prefers_iff (List.nodup_reverse.2 hl) hab, prefers_iff hl (Ne.symm hab)]
  rw [show [a, b] = [b, a].reverse from rfl, List.reverse_sublist]

lemma prefers_append_cross {l₁ l₂ : List ℕ} {a b : ℕ} (ha : a ∈ l₁) (hb : b ∈ l₂)
    (hb1 : b ∉ l₁) : Prefers (l₁ ++ l₂) a b := by
  refine ⟨List.mem_append_left _ ha, List.mem_append_right _ hb, ?_⟩
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb1]
  have := List.idxOf_lt_length_of_mem ha
  omega

lemma prefers_append_left {l₁ l₂ : List ℕ} {a b : ℕ} (ha : a ∈ l₁) (hb : b ∈ l₁) :
    Prefers (l₁ ++ l₂) a b ↔ Prefers l₁ a b := by
  simp only [Prefers, List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb,
    List.mem_append, ha, hb, true_or, true_and]

lemma prefers_append_right {l₁ l₂ : List ℕ} {a b : ℕ} (ha : a ∉ l₁) (hb : b ∉ l₁) :
    Prefers (l₁ ++ l₂) a b ↔ Prefers l₂ a b := by
  simp only [Prefers, List.idxOf_append_of_notMem ha, List.idxOf_append_of_notMem hb,
    List.mem_append, ha, hb, false_or, Nat.add_lt_add_iff_left]

/-! ### McGarvey votes -/

lemma margin_append (V₁ V₂ : List (List ℕ)) (a b : ℕ) :
    margin (V₁ ++ V₂) a b = margin V₁ a b + margin V₂ a b := by
  simp [margin, List.filter_append]

lemma margin_flatMap {ι : Type} (A : List ι) (f : ι → List (List ℕ)) (a b : ℕ) :
    margin (A.flatMap f) a b = (A.map fun e => margin (f e) a b).sum := by
  induction A with
  | nil => simp [margin]
  | cons e A ih => simp [List.flatMap_cons, margin_append, ih]

lemma margin_pair (V₁ V₂ : List ℕ) (a b : ℕ) :
    margin [V₁, V₂] a b = (if Prefers V₁ a b then 1 else 0) + (if Prefers V₂ a b then 1 else 0) := by
  simp only [margin, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

lemma mem_rest {all : List ℕ} {x y c : ℕ} : c ∈ rest all x y ↔ c ∈ all ∧ c ≠ x ∧ c ≠ y := by
  simp [rest]

/-- The single-arc identity behind McGarvey's construction. -/
lemma pair_identity {all : List ℕ} (hall : all.Nodup) {x y a b : ℕ} (hxy : x ≠ y)
    (ha : a ∈ all) (hb : b ∈ all) (hab : a ≠ b) :
    (margin (pairVotes all (x, y)) b a : ℤ) + (if a = x ∧ b = y then 1 else 0) =
      1 + (if a = y ∧ b = x then 1 else 0) := by
  have hrn : (rest all x y).Nodup := hall.filter _
  have hxr : x ∉ rest all x y := by simp [mem_rest]
  have hyr : y ∉ rest all x y := by simp [mem_rest]
  have hxr' : x ∉ (rest all x y).reverse := by simpa using hxr
  have hyr' : y ∉ (rest all x y).reverse := by simpa using hyr
  have pxy : Prefers [x, y] x y := ⟨by simp, by simp, by simp [List.idxOf_cons_ne _ hxy]⟩
  have npyx : ¬ Prefers [x, y] y x := prefers_asymm pxy
  simp only [pairVotes, margin_pair]
  have hmem : ∀ c ∈ all, c = x ∨ c = y ∨ c ∈ rest all x y := by
    intro c hc
    by_cases h1 : c = x
    · exact Or.inl h1
    · by_cases h2 : c = y
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (mem_rest.2 ⟨hc, h1, h2⟩))
  rcases hmem a ha with rfl | rfl | har <;> rcases hmem b hb with rfl | rfl | hbr
  · exact absurd rfl hab
  · -- a = x, b = y
    rw [if_neg (by rw [prefers_append_left (by simp) (by simp)]; exact npyx),
      if_neg (by rw [prefers_append_right hyr' hxr']; exact npyx)]
    simp [hxy]
  · -- a = x, b ∈ rest
    have h1 : ¬ Prefers ([a, y] ++ rest all a y) b a :=
      prefers_asymm (prefers_append_cross (by simp) hbr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 hbr).2.1, (mem_rest.1 hbr).2.2⟩))
    have h2 : Prefers ((rest all a y).reverse ++ [a, y]) b a :=
      prefers_append_cross (by simpa using hbr) (by simp) hxr'
    rw [if_neg h1, if_pos h2]
    have : b ≠ y := (mem_rest.1 hbr).2.2
    simp [this, (mem_rest.1 hbr).2.1]
  · -- a = y, b = x
    rw [if_pos (by rw [prefers_append_left (by simp) (by simp)]; exact pxy),
      if_pos (by rw [prefers_append_right hxr' hyr']; exact pxy)]
    simp [hxy]
  · exact absurd rfl hab
  · -- a = y, b ∈ rest
    have h1 : ¬ Prefers ([x, a] ++ rest all x a) b a :=
      prefers_asymm (prefers_append_cross (by simp) hbr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 hbr).2.1, (mem_rest.1 hbr).2.2⟩))
    have h2 : Prefers ((rest all x a).reverse ++ [x, a]) b a :=
      prefers_append_cross (by simpa using hbr) (by simp) hyr'
    rw [if_neg h1, if_pos h2]
    simp [(mem_rest.1 hbr).2.1, (mem_rest.1 hbr).2.2]
  · -- a ∈ rest, b = x
    have h1 : Prefers ([b, y] ++ rest all b y) b a :=
      prefers_append_cross (by simp) har (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 har).2.1, (mem_rest.1 har).2.2⟩)
    have h2 : ¬ Prefers ((rest all b y).reverse ++ [b, y]) b a :=
      prefers_asymm (prefers_append_cross (by simpa using har) (by simp) hxr')
    rw [if_pos h1, if_neg h2]
    simp [(mem_rest.1 har).2.1, (mem_rest.1 har).2.2]
  · -- a ∈ rest, b = y
    have h1 : Prefers ([x, b] ++ rest all x b) b a :=
      prefers_append_cross (by simp) har (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 har).2.1, (mem_rest.1 har).2.2⟩)
    have h2 : ¬ Prefers ((rest all x b).reverse ++ [x, b]) b a :=
      prefers_asymm (prefers_append_cross (by simpa using har) (by simp) hyr')
    rw [if_pos h1, if_neg h2]
    simp [(mem_rest.1 har).2.1, (mem_rest.1 har).2.2]
  · -- both in rest
    have hba := (mem_rest.1 hbr)
    have haa := (mem_rest.1 har)
    have e1 : Prefers ([x, y] ++ rest all x y) b a ↔ Prefers (rest all x y) b a :=
      prefers_append_right (by simp; exact ⟨hba.2.1, hba.2.2⟩) (by simp; exact ⟨haa.2.1, haa.2.2⟩)
    have e2 : Prefers ((rest all x y).reverse ++ [x, y]) b a ↔ Prefers (rest all x y) a b :=
      (prefers_append_left (by simpa using hbr) (by simpa using har)).trans
        (prefers_reverse hrn (Ne.symm hab))
    rcases prefers_total har hbr hab with h | h
    · rw [if_neg (fun h' => prefers_asymm h (e1.1 h')), if_pos (e2.2 h)]
      simp [haa.2.1, haa.2.2]
    · rw [if_pos (e1.2 h), if_neg (fun h' => prefers_asymm h (e2.1 h'))]
      simp [haa.2.1, haa.2.2]


/-! ### The score formula -/

/-- Number of arcs going forward (`fwd`) or backward (`back`) in a ranking. -/
def fwd (A : List (ℕ × ℕ)) (r : List ℕ) : ℕ := (A.filter fun e => decide (Prefers r e.1 e.2)).length
def back (A : List (ℕ × ℕ)) (r : List ℕ) : ℕ := (A.filter fun e => decide (Prefers r e.2 e.1)).length

lemma kemenyScore_cast (V : List (List ℕ)) (r : List ℕ) :
    (kemenyScore V r : ℤ) = psum (fun a b => (margin V b a : ℤ)) r := by
  induction r with
  | nil => simp [kemenyScore, psum]
  | cons a t ih =>
    simp only [kemenyScore, psum, Nat.cast_add, ih, Nat.cast_list_sum, List.map_map]
    rfl

lemma arc_identity {all : List ℕ} (hall : all.Nodup) {r : List ℕ} (hr : r.Nodup)
    (hrs : ∀ c ∈ r, c ∈ all) {x y : ℕ} (hxy : x ≠ y) :
    psum (fun a b => (margin (pairVotes all (x, y)) b a : ℤ)) r +
        (if Prefers r x y then 1 else 0) =
      psum (fun _ _ => 1) r + (if Prefers r y x then 1 else 0) := by
  have h1 : (if Prefers r x y then (1 : ℤ) else 0) =
      psum (fun a b => if a = x ∧ b = y then 1 else 0) r := by
    rw [psum_ind hr x y hxy]
    by_cases h : [x, y].Sublist r
    · rw [if_pos h, if_pos ((prefers_iff hr hxy).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((prefers_iff hr hxy).1 h'))]
  have h2 : (if Prefers r y x then (1 : ℤ) else 0) =
      psum (fun a b => if a = y ∧ b = x then 1 else 0) r := by
    rw [psum_ind hr y x (Ne.symm hxy)]
    by_cases h : [y, x].Sublist r
    · rw [if_pos h, if_pos ((prefers_iff hr (Ne.symm hxy)).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((prefers_iff hr (Ne.symm hxy)).1 h'))]
  rw [h1, h2, ← psum_add, ← psum_add]
  exact psum_congr hr fun a ha b hb hab =>
    pair_identity hall hxy (hrs a ha) (hrs b hb) hab

/-- McGarvey: `score + fwd = |A| · #pairs + back`. -/
lemma score_formula {all : List ℕ} (hall : all.Nodup) (A : List (ℕ × ℕ))
    (hA : ∀ e ∈ A, e.1 ≠ e.2) {r : List ℕ} (hr : r.Nodup) (hrs : ∀ c ∈ r, c ∈ all) :
    (kemenyScore (mcVotes all A) r : ℤ) + fwd A r = A.length * psum (fun _ _ => 1) r + back A r := by
  rw [kemenyScore_cast]
  induction A with
  | nil => simp [mcVotes, margin, fwd, back, psum_zero]
  | cons e A ih =>
    have he := hA e (by simp)
    have ih' := ih (fun e' he' => hA e' (by simp [he']))
    have hm : psum (fun a b => (margin (mcVotes all (e :: A)) b a : ℤ)) r =
        psum (fun a b => (margin (pairVotes all e) b a : ℤ)) r +
          psum (fun a b => (margin (mcVotes all A) b a : ℤ)) r := by
      rw [← psum_add]
      congr 1; funext a b
      simp [mcVotes, List.flatMap_cons, margin_append]
    have ha := arc_identity hall hr hrs he
    rw [hm]
    simp only [fwd, back, List.filter_cons, List.length_cons] at ih' ⊢
    split_ifs at ha ⊢ with hf hb hb <;> simp_all <;> push_cast <;> linarith

lemma fwd_add_back {A : List (ℕ × ℕ)} (hA : ∀ e ∈ A, e.1 ≠ e.2) {r : List ℕ} :
    fwd A r + back A r = (A.filter fun e => decide (e.1 ∈ r ∧ e.2 ∈ r)).length := by
  induction A with
  | nil => simp [fwd, back]
  | cons e A ih =>
    have he := hA e (by simp)
    have ih' := ih (fun e' he' => hA e' (by simp [he']))
    simp only [fwd, back, List.filter_cons] at ih' ⊢
    by_cases hin : e.1 ∈ r ∧ e.2 ∈ r
    · rcases prefers_total hin.1 hin.2 he with h | h
      · have h' := prefers_asymm h
        simp only [h, h', hin, decide_true, decide_false, if_true, if_false,
          List.length_cons, and_self, Bool.false_eq_true]
        omega
      · have h' := prefers_asymm h
        simp only [h, h', hin, decide_true, decide_false, if_true, if_false,
          List.length_cons, and_self, Bool.false_eq_true]
        omega
    · have h1 : ¬ Prefers r e.1 e.2 := fun h => hin ⟨h.1, h.2.1⟩
      have h2 : ¬ Prefers r e.2 e.1 := fun h => hin ⟨h.2.1, h.1⟩
      simp only [h1, h2, hin, decide_false, if_false, Bool.false_eq_true]
      exact ih'

/-- Comparing two rankings of the same candidates in a McGarvey election. -/
lemma score_le_iff {all : List ℕ} (hall : all.Nodup) {A : List (ℕ × ℕ)}
    (hA : ∀ e ∈ A, e.1 ≠ e.2) {C : Finset ℕ} (hC : ∀ c ∈ C, c ∈ all) {r r' : List ℕ}
    (hr : IsRanking C r) (hr' : IsRanking C r') :
    kemenyScore (mcVotes all A) r ≤ kemenyScore (mcVotes all A) r' ↔ back A r ≤ back A r' := by
  have hmem : ∀ l : List ℕ, IsRanking C l → ∀ c ∈ l, c ∈ all := fun l hl c hc =>
    hC c (by rw [← hl.2]; exact List.mem_toFinset.2 hc)
  have f1 := score_formula hall A hA hr.1 (hmem r hr)
  have f2 := score_formula hall A hA hr'.1 (hmem r' hr')
  have hlen : r.length = r'.length := by
    rw [← List.toFinset_card_of_nodup hr.1, ← List.toFinset_card_of_nodup hr'.1, hr.2, hr'.2]
  rw [psum_one_eq hlen] at f1
  have hfb : fwd A r + back A r = fwd A r' + back A r' := by
    rw [fwd_add_back hA, fwd_add_back hA]
    congr 1
    apply List.filter_congr
    intro e _
    have : ∀ c, c ∈ r ↔ c ∈ r' := fun c => by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hr.2, hr'.2]
    simp [this]
  have hfb' : ((fwd A r : ℕ) : ℤ) + back A r = fwd A r' + back A r' := by exact_mod_cast hfb
  constructor
  · intro h
    have : (kemenyScore (mcVotes all A) r : ℤ) ≤ kemenyScore (mcVotes all A) r' := by exact_mod_cast h
    have : (back A r : ℤ) ≤ back A r' := by linarith
    exact_mod_cast this
  · intro h
    have : (back A r : ℤ) ≤ back A r' := by exact_mod_cast h
    have : (kemenyScore (mcVotes all A) r : ℤ) ≤ kemenyScore (mcVotes all A) r' := by linarith
    exact_mod_cast this

end VHC.Kem


/-! Karp's vertex cover → feedback arc set graph, in ranking form
(Hemaspaandra–Spakowski–Vogel 2005, Lemma 4.8). -/

namespace VHC.Kem

@[simp] lemma vx_div (v : ℕ) : vx v / 2 = v := by unfold vx; omega
@[simp] lemma vp_div (v : ℕ) : vp v / 2 = v := by unfold vp; omega
@[simp] lemma vx_inj {a b : ℕ} : vx a = vx b ↔ a = b := by unfold vx; omega
@[simp] lemma vp_inj {a b : ℕ} : vp a = vp b ↔ a = b := by unfold vp; omega
@[simp] lemma vx_ne_vp (a b : ℕ) : vx a ≠ vp b := by unfold vx vp; omega
@[simp] lemma vp_ne_vx (a b : ℕ) : vp a ≠ vx b := by unfold vx vp; omega

/-- Current candidates: `v` for `v ∈ S`, `v'` for every `v ∈ U`. -/
def Ccur (U S : Finset ℕ) : Finset ℕ := S.image vx ∪ U.image vp

lemma mem_Ccur {U S : Finset ℕ} {c : ℕ} :
    c ∈ Ccur U S ↔ (∃ v ∈ S, c = vx v) ∨ ∃ v ∈ U, c = vp v := by
  simp [Ccur, eq_comm]

section
variable {U S : Finset ℕ} {E A : List (ℕ × ℕ)}

/-- Hypotheses on the arc list. -/
structure ArcsOK (U : Finset ℕ) (E A : List (ℕ × ℕ)) : Prop where
  nodup : A.Nodup
  shape : ∀ e ∈ A, (∃ v ∈ U, e = (vx v, vp v)) ∨
    ∃ a ∈ U, ∃ b ∈ U, ((a, b) ∈ E ∨ (b, a) ∈ E) ∧ e = (vp a, vx b)
  vv : ∀ v ∈ U, (vx v, vp v) ∈ A
  ee : ∀ e ∈ E, e.1 ∈ U → e.2 ∈ U → (vp e.1, vx e.2) ∈ A ∧ (vp e.2, vx e.1) ∈ A

lemma mem_of_ranking {C : Finset ℕ} {r : List ℕ} (hr : IsRanking C r) {c : ℕ} :
    c ∈ r ↔ c ∈ C := by rw [← hr.2, List.mem_toFinset]

/-- Extraction: every ranking yields a vertex cover no larger than its backward arcs. -/
lemma extract (hA : ArcsOK U E A) (hE : Loopless E) (hSU : S ⊆ U) {r : List ℕ}
    (hr : IsRanking (Ccur U S) r) (h : ℕ) :
    ∃ X, IsVertexCover S E X ∧ X.card ≤ back A r ∧
      (r.head? = some (vp h) → h ∈ S → h ∈ X) := by
  classical
  let X : Finset ℕ :=
    ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).toFinset.filter (· ∈ S)
  have hXmem : ∀ e ∈ A, Prefers r e.2 e.1 → e.1 / 2 ∈ S → e.1 / 2 ∈ X := by
    intro e he hb hs
    simp only [X, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨⟨e, ⟨he, hb⟩, rfl⟩, hs⟩
  have hin : ∀ c, c ∈ r ↔ c ∈ Ccur U S := fun c => mem_of_ranking hr
  have hvx : ∀ v ∈ S, vx v ∈ r := fun v hv => (hin _).2 (mem_Ccur.2 (Or.inl ⟨v, hv, rfl⟩))
  have hvp : ∀ v ∈ U, vp v ∈ r := fun v hv => (hin _).2 (mem_Ccur.2 (Or.inr ⟨v, hv, rfl⟩))
  -- an arc with both endpoints present goes forward unless its source's vertex is in `X`
  have fwd_of : ∀ e ∈ A, e.1 ∈ r → e.2 ∈ r → e.1 / 2 ∈ S → e.1 / 2 ∉ X → Prefers r e.1 e.2 := by
    intro e he h1 h2 hs hX
    have hne : e.1 ≠ e.2 := by
      rcases hA.shape e he with ⟨v, -, rfl⟩ | ⟨a, -, b, -, -, rfl⟩ <;> simp
    rcases prefers_total h1 h2 hne with hp | hp
    · exact hp
    · exact absurd (hXmem e he hp hs) hX
  refine ⟨X, ⟨fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩, ?_, ?_⟩
  · intro e he h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hab : e.1 ≠ e.2 := hE e he
    have hU1 := hSU h1
    have hU2 := hSU h2
    obtain ⟨hab1, hab2⟩ := hA.ee e he hU1 hU2
    have p1 := fwd_of _ (hA.vv _ hU1) (hvx _ h1) (hvp _ hU1) (by simpa using h1) (by simpa using ha)
    have p2 := fwd_of _ hab1 (hvp _ hU1) (hvx _ h2) (by simpa using h1) (by simpa using ha)
    have p3 := fwd_of _ (hA.vv _ hU2) (hvx _ h2) (hvp _ hU2) (by simpa using h2) (by simpa using hb)
    have p4 := fwd_of _ hab2 (hvp _ hU2) (hvx _ h1) (by simpa using h2) (by simpa using hb)
    have := p1.2.2; have := p2.2.2; have := p3.2.2; have := p4.2.2
    simp only at *
    omega
  · calc X.card ≤ ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).toFinset.card :=
          Finset.card_filter_le _ _
      _ ≤ ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).length :=
          List.toFinset_card_le _
      _ = back A r := by simp [back]
  · intro hhead hS
    have hhU := hSU hS
    obtain ⟨t, rfl⟩ : ∃ t, r = vp h :: t := by
      cases r with
      | nil => simp at hhead
      | cons c t => simp at hhead; exact ⟨t, by rw [hhead]⟩
    have hb : Prefers (vp h :: t) (vp h) (vx h) := by
      refine ⟨by simp, hvx h hS, ?_⟩
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (vp_ne_vx h h)]
      exact Nat.succ_pos _
    simpa using hXmem _ (hA.vv h hhU) hb (by simpa using hS)


lemma exists_list_head (P : Finset ℕ) (h : ℕ) :
    ∃ l : List ℕ, l.Nodup ∧ (∀ c, c ∈ l ↔ c ∈ P) ∧ (h ∈ P → l.head? = some h) := by
  classical
  by_cases hh : h ∈ P
  · refine ⟨h :: (P.erase h).toList, ?_, ?_, fun _ => rfl⟩
    · exact List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩
    · intro c
      simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨-, hc⟩) <;> assumption
      · intro hc; by_cases hch : c = h
        · exact Or.inl hch
        · exact Or.inr ⟨hch, hc⟩
  · exact ⟨P.toList, Finset.nodup_toList _, fun c => Finset.mem_toList, fun h' => absurd h' hh⟩

/-- Construction: a vertex cover `X` yields a ranking with at most `|X|` backward arcs, starting
with `h'` when `h ∈ X`. -/
lemma construct (hA : ArcsOK U E A) (hSU : S ⊆ U) {X : Finset ℕ} (hX : IsVertexCover S E X)
    (h : ℕ) :
    ∃ r, IsRanking (Ccur U S) r ∧ back A r ≤ X.card ∧ (h ∈ X → r.head? = some (vp h)) := by
  classical
  have hXS := hX.1
  obtain ⟨l1, hl1n, hl1m, hl1h⟩ := exists_list_head (X ∪ (U \ S)) h
  let L1 := l1.map vp
  let L2 := (S \ X).toList.map vx
  let L3 := (S \ X).toList.map vp
  let L4 := X.toList.map vx
  let r := L1 ++ (L2 ++ (L3 ++ L4))
  have m1 : ∀ c, c ∈ L1 ↔ ∃ v, (v ∈ X ∨ (v ∈ U ∧ v ∉ S)) ∧ c = vp v := by
    intro c; simp only [L1, List.mem_map, hl1m, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m2 : ∀ c, c ∈ L2 ↔ ∃ v, (v ∈ S ∧ v ∉ X) ∧ c = vx v := by
    intro c; simp only [L2, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m3 : ∀ c, c ∈ L3 ↔ ∃ v, (v ∈ S ∧ v ∉ X) ∧ c = vp v := by
    intro c; simp only [L3, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m4 : ∀ c, c ∈ L4 ↔ ∃ v, v ∈ X ∧ c = vx v := by
    intro c; simp only [L4, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have vp_inj' : Function.Injective vp := fun a b h => vp_inj.1 h
  have vx_inj' : Function.Injective vx := fun a b h => vx_inj.1 h
  have n1 : L1.Nodup := hl1n.map vp_inj'
  have n2 : L2.Nodup := (Finset.nodup_toList _).map vx_inj'
  have n3 : L3.Nodup := (Finset.nodup_toList _).map vp_inj'
  have n4 : L4.Nodup := (Finset.nodup_toList _).map vx_inj'
  -- disjointness facts
  have d34 : ∀ c ∈ L4, c ∉ L3 := by
    intro c h4 h3; obtain ⟨v, -, rfl⟩ := (m4 c).1 h4; obtain ⟨w, -, hw⟩ := (m3 _).1 h3
    exact vx_ne_vp _ _ hw
  have d2 : ∀ c ∈ L3 ++ L4, c ∉ L2 := by
    intro c hc h2; obtain ⟨v, hv, rfl⟩ := (m2 c).1 h2
    rcases List.mem_append.1 hc with h3 | h4
    · obtain ⟨w, -, hw⟩ := (m3 _).1 h3; exact vx_ne_vp _ _ hw
    · obtain ⟨w, hw, hw'⟩ := (m4 _).1 h4; rw [vx_inj] at hw'; subst hw'; exact hv.2 hw
  have d1 : ∀ c ∈ L2 ++ (L3 ++ L4), c ∉ L1 := by
    intro c hc h1; obtain ⟨v, hv, rfl⟩ := (m1 c).1 h1
    rcases List.mem_append.1 hc with h2 | hc
    · obtain ⟨w, -, hw⟩ := (m2 _).1 h2; exact vx_ne_vp _ _ hw.symm
    rcases List.mem_append.1 hc with h3 | h4
    · obtain ⟨w, hw, hw'⟩ := (m3 _).1 h3; rw [vp_inj] at hw'; subst hw'
      rcases hv with hv | hv
      · exact hw.2 hv
      · exact hv.2 hw.1
    · obtain ⟨w, -, hw⟩ := (m4 _).1 h4; exact vx_ne_vp _ _ hw.symm
  have nr : r.Nodup := by
    refine List.nodup_append.2 ⟨n1, List.nodup_append.2 ⟨n2, List.nodup_append.2 ⟨n3, n4, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb hab; subst hab; exact d34 a hb ha
    · intro a ha b hb hab; subst hab; exact d2 a hb ha
    · intro a ha b hb hab; subst hab; exact d1 a hb ha
  have memr : ∀ c, c ∈ r ↔ c ∈ Ccur U S := by
    intro c
    simp only [r, List.mem_append, m1, m2, m3, m4, mem_Ccur]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · rcases hv with hv | hv
        · exact Or.inr ⟨v, hSU (hXS hv), rfl⟩
        · exact Or.inr ⟨v, hv.1, rfl⟩
      · exact Or.inl ⟨v, hv.1, rfl⟩
      · exact Or.inr ⟨v, hSU hv.1, rfl⟩
      · exact Or.inl ⟨v, hXS hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · by_cases hvX : v ∈ X
        · exact Or.inr (Or.inr (Or.inr ⟨v, hvX, rfl⟩))
        · exact Or.inr (Or.inl ⟨v, ⟨hv, hvX⟩, rfl⟩)
      · by_cases hvX : v ∈ X
        · exact Or.inl ⟨v, Or.inl hvX, rfl⟩
        · by_cases hvS : v ∈ S
          · exact Or.inr (Or.inr (Or.inl ⟨v, ⟨hvS, hvX⟩, rfl⟩))
          · exact Or.inl ⟨v, Or.inr ⟨hv, hvS⟩, rfl⟩
  have hrank : IsRanking (Ccur U S) r := ⟨nr, by ext c; rw [List.mem_toFinset]; exact memr c⟩
  -- forward relations between segments
  have f1 : ∀ a ∈ L1, ∀ b ∈ L2 ++ (L3 ++ L4), Prefers r a b := fun a ha b hb =>
    prefers_append_cross ha hb (d1 b hb)
  have f2 : ∀ a ∈ L2, ∀ b ∈ L3 ++ L4, Prefers r a b := fun a ha b hb => by
    have ha1 : a ∉ L1 := d1 a (List.mem_append_left _ ha)
    have hb1 : b ∉ L1 := d1 b (List.mem_append_right _ hb)
    exact (prefers_append_right ha1 hb1).2 (prefers_append_cross ha hb (d2 b hb))
  have f3 : ∀ a ∈ L3, ∀ b ∈ L4, Prefers r a b := fun a ha b hb => by
    have ha1 : a ∉ L1 := d1 a (List.mem_append_right _ (List.mem_append_left _ ha))
    have hb1 : b ∉ L1 := d1 b (List.mem_append_right _ (List.mem_append_right _ hb))
    have ha2 : a ∉ L2 := d2 a (List.mem_append_left _ ha)
    have hb2 : b ∉ L2 := d2 b (List.mem_append_right _ hb)
    exact (prefers_append_right ha1 hb1).2 ((prefers_append_right ha2 hb2).2
      (prefers_append_cross ha hb (d34 b hb)))
  have hback : ∀ e ∈ A, Prefers r e.2 e.1 → e ∈ X.image fun x => (vx x, vp x) := by
    intro e he hb
    have h2r := (memr _).1 hb.1
    have h1r := (memr _).1 hb.2.1
    rcases hA.shape e he with ⟨v, hvU, rfl⟩ | ⟨a, haU, b, hbU, hab, rfl⟩
    · by_cases hvX : v ∈ X
      · exact Finset.mem_image.2 ⟨v, hvX, rfl⟩
      · exfalso
        have hvS : v ∈ S := by
          rcases mem_Ccur.1 h1r with ⟨w, hw, hw'⟩ | ⟨w, -, hw'⟩
          · simp at hw'; rw [hw']; exact hw
          · exact absurd hw' (vx_ne_vp _ _)
        exact prefers_asymm (f2 _ ((m2 _).2 ⟨v, ⟨hvS, hvX⟩, rfl⟩) _
          (List.mem_append_left _ ((m3 _).2 ⟨v, ⟨hvS, hvX⟩, rfl⟩))) hb
    · exfalso
      have hbS : b ∈ S := by
        rcases mem_Ccur.1 h2r with ⟨w, hw, hw'⟩ | ⟨w, -, hw'⟩
        · simp at hw'; rw [hw']; exact hw
        · exact absurd hw' (vx_ne_vp _ _)
      have hbseg : vx b ∈ L2 ++ (L3 ++ L4) := by
        by_cases hbX : b ∈ X
        · exact List.mem_append_right _ (List.mem_append_right _ ((m4 _).2 ⟨b, hbX, rfl⟩))
        · exact List.mem_append_left _ ((m2 _).2 ⟨b, ⟨hbS, hbX⟩, rfl⟩)
      by_cases haP : a ∈ X ∨ (a ∈ U ∧ a ∉ S)
      · exact prefers_asymm (f1 _ ((m1 _).2 ⟨a, haP, rfl⟩) _ hbseg) hb
      · push Not at haP
        have haS : a ∈ S := haP.2 haU
        have hbX : b ∈ X := by
          rcases hab with hab | hab
          · exact (hX.2 _ hab haS hbS).resolve_left haP.1
          · exact (hX.2 _ hab hbS haS).resolve_right haP.1
        exact prefers_asymm (f3 _ ((m3 _).2 ⟨a, ⟨haS, haP.1⟩, rfl⟩) _ ((m4 _).2 ⟨b, hbX, rfl⟩)) hb
  refine ⟨r, hrank, ?_, ?_⟩
  · have hsub : (A.filter fun e => decide (Prefers r e.2 e.1)).toFinset ⊆
        X.image fun x => (vx x, vp x) := by
      intro e he
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      exact hback e he.1 he.2
    calc back A r = (A.filter fun e => decide (Prefers r e.2 e.1)).toFinset.card := by
          rw [back, List.toFinset_card_of_nodup (hA.nodup.filter _)]
      _ ≤ (X.image fun x => (vx x, vp x)).card := Finset.card_le_card hsub
      _ ≤ X.card := Finset.card_image_le
  · intro hhX
    have : l1.head? = some h := hl1h (Finset.mem_union_left _ hhX)
    cases l1 with
    | nil => simp at this
    | cons c t =>
      simp at this
      subst this
      rfl

/-- **HSV Lemma 4.8 in ranking form.** `ĥ` is in a minimum vertex cover of `(S, E)` iff some
ranking of the current candidates with the fewest backward arcs starts with `ĥ'`. -/
theorem minVC_iff (hA : ArcsOK U E A) (hE : Loopless E) (hSU : S ⊆ U) {h : ℕ} (hh : h ∈ S) :
    InMinVertexCover S E h ↔ ∃ r, IsRanking (Ccur U S) r ∧ r.head? = some (vp h) ∧
      ∀ r', IsRanking (Ccur U S) r' → back A r ≤ back A r' := by
  constructor
  · rintro ⟨X, hX, hhX, hmin⟩
    obtain ⟨r, hr, hb, hhead⟩ := construct hA hSU hX h
    refine ⟨r, hr, hhead hhX, fun r' hr' => ?_⟩
    obtain ⟨Y, hY, hYc, -⟩ := extract hA hE hSU hr' h
    exact hb.trans ((hmin Y hY).trans hYc)
  · rintro ⟨r, hr, hhead, hopt⟩
    obtain ⟨X, hX, hXc, hXh⟩ := extract hA hE hSU hr h
    refine ⟨X, hX, hXh hhead hh, fun Y hY => ?_⟩
    obtain ⟨r', hr', hb', -⟩ := construct hA hSU hY h
    exact hXc.trans ((hopt r' hr').trans hb')

end

end VHC.Kem


/-! Single-voter arcs (Kemeny′) and Karp's digraph with all vertex candidates present. -/

namespace VHC.KemP
open VHC.Kem

lemma prefers_pair {x y a b : ℕ} (hxy : x ≠ y) : Prefers [x, y] a b ↔ a = x ∧ b = y := by
  constructor
  · rintro ⟨ha, hb, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp at h
    · exact ⟨rfl, rfl⟩
    · simp [List.idxOf_cons_ne _ hxy] at h
    · simp [List.idxOf_cons_ne _ hxy] at h
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, by simp [List.idxOf_cons_ne _ hxy]⟩

/-- With one voter per arc, the Kemeny score is the number of backward arcs. -/
lemma score_eq_back (A : List (ℕ × ℕ)) (hA : ∀ e ∈ A, e.1 ≠ e.2) {r : List ℕ} (hr : r.Nodup) :
    kemenyScore (A.map vote) r = back A r := by
  have key : (kemenyScore (A.map vote) r : ℤ) = back A r := by
    rw [kemenyScore_cast]
    induction A with
    | nil => simp [margin, back, psum_zero]
    | cons e A ih =>
      have he := hA e (by simp)
      have ih' := ih (fun e' he' => hA e' (by simp [he']))
      have hm : psum (fun a b => (margin ((e :: A).map vote) b a : ℤ)) r =
          psum (fun a b => if a = e.2 ∧ b = e.1 then 1 else 0) r +
            psum (fun a b => (margin (A.map vote) b a : ℤ)) r := by
        rw [← psum_add]
        congr 1; funext a b
        rw [List.map_cons, show vote e :: A.map vote = [vote e] ++ A.map vote from rfl,
          margin_append]
        have : margin [vote e] b a = if a = e.2 ∧ b = e.1 then 1 else 0 := by
          simp only [margin, vote, List.filter_cons, List.filter_nil]
          by_cases h : Prefers [e.1, e.2] b a
          · rw [if_pos (decide_eq_true h)]
            rw [prefers_pair he] at h
            simp [h.1, h.2]
          · rw [if_neg (by simpa using h)]
            rw [prefers_pair he] at h
            simp only [List.length_nil]
            rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
        rw [this]; push_cast; ring
      rw [hm, ih', psum_ind hr e.2 e.1 (Ne.symm he)]
      simp only [back, List.filter_cons]
      by_cases h : Prefers r e.2 e.1
      · rw [if_pos ((prefers_iff hr (Ne.symm he)).1 h), if_pos (decide_eq_true h)]
        simp; ring
      · rw [if_neg (fun h' => h ((prefers_iff hr (Ne.symm he)).2 h')),
          if_neg (by simpa using h)]
        simp
  exact_mod_cast key

/-- All vertex candidates present. -/
def Call (U : Finset ℕ) : Finset ℕ := U.image vx ∪ U.image vp

lemma mem_Call {U : Finset ℕ} {c : ℕ} :
    c ∈ Call U ↔ (∃ v ∈ U, c = vx v) ∨ ∃ v ∈ U, c = vp v := by
  simp [Call, eq_comm]

structure ArcsOK2 (U S : Finset ℕ) (E A : List (ℕ × ℕ)) : Prop where
  nodup : A.Nodup
  shape : ∀ e ∈ A, (∃ v ∈ S, e = (vx v, vp v)) ∨
    ∃ a ∈ U, ∃ b ∈ U, ((a, b) ∈ E ∨ (b, a) ∈ E) ∧ e = (vp a, vx b)
  vv : ∀ v ∈ S, (vx v, vp v) ∈ A
  ee : ∀ e ∈ E, e.1 ∈ U → e.2 ∈ U → (vp e.1, vx e.2) ∈ A ∧ (vp e.2, vx e.1) ∈ A

section
variable {U S : Finset ℕ} {E A : List (ℕ × ℕ)}

lemma extract2 (hA : ArcsOK2 U S E A) (hE : Loopless E) (hSU : S ⊆ U) {r : List ℕ}
    (hr : IsRanking (Call U) r) (h : ℕ) :
    ∃ X, IsVertexCover S E X ∧ X.card ≤ back A r ∧
      (r.head? = some (vp h) → h ∈ S → h ∈ X) := by
  classical
  let X : Finset ℕ :=
    ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).toFinset.filter (· ∈ S)
  have hXmem : ∀ e ∈ A, Prefers r e.2 e.1 → e.1 / 2 ∈ S → e.1 / 2 ∈ X := by
    intro e he hb hs
    simp only [X, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨⟨e, ⟨he, hb⟩, rfl⟩, hs⟩
  have hin : ∀ c, c ∈ r ↔ c ∈ Call U := fun c => mem_of_ranking hr
  have hvx : ∀ v ∈ U, vx v ∈ r := fun v hv => (hin _).2 (mem_Call.2 (Or.inl ⟨v, hv, rfl⟩))
  have hvp : ∀ v ∈ U, vp v ∈ r := fun v hv => (hin _).2 (mem_Call.2 (Or.inr ⟨v, hv, rfl⟩))
  have fwd_of : ∀ e ∈ A, e.1 ∈ r → e.2 ∈ r → e.1 / 2 ∈ S → e.1 / 2 ∉ X → Prefers r e.1 e.2 := by
    intro e he h1 h2 hs hX
    have hne : e.1 ≠ e.2 := by
      rcases hA.shape e he with ⟨v, -, rfl⟩ | ⟨a, -, b, -, -, rfl⟩ <;> simp
    rcases prefers_total h1 h2 hne with hp | hp
    · exact hp
    · exact absurd (hXmem e he hp hs) hX
  refine ⟨X, ⟨fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩, ?_, ?_⟩
  · intro e he h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hU1 := hSU h1
    have hU2 := hSU h2
    obtain ⟨hab1, hab2⟩ := hA.ee e he hU1 hU2
    have p1 := fwd_of _ (hA.vv _ h1) (hvx _ hU1) (hvp _ hU1) (by simpa using h1) (by simpa using ha)
    have p2 := fwd_of _ hab1 (hvp _ hU1) (hvx _ hU2) (by simpa using h1) (by simpa using ha)
    have p3 := fwd_of _ (hA.vv _ h2) (hvx _ hU2) (hvp _ hU2) (by simpa using h2) (by simpa using hb)
    have p4 := fwd_of _ hab2 (hvp _ hU2) (hvx _ hU1) (by simpa using h2) (by simpa using hb)
    have := p1.2.2; have := p2.2.2; have := p3.2.2; have := p4.2.2
    simp only at *
    omega
  · calc X.card ≤ ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).toFinset.card :=
          Finset.card_filter_le _ _
      _ ≤ ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).length :=
          List.toFinset_card_le _
      _ = back A r := by simp [back]
  · intro hhead hS
    have hhU := hSU hS
    obtain ⟨t, rfl⟩ : ∃ t, r = vp h :: t := by
      cases r with
      | nil => simp at hhead
      | cons c t => simp at hhead; exact ⟨t, by rw [hhead]⟩
    have hb : Prefers (vp h :: t) (vp h) (vx h) := by
      refine ⟨by simp, hvx h hhU, ?_⟩
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (vp_ne_vx h h)]
      exact Nat.succ_pos _
    simpa using hXmem _ (hA.vv h hS) hb (by simpa using hS)

/-- Construction: a vertex cover `X` yields a ranking with at most `|X|` backward arcs, starting
with `h'` when `h ∈ X`. -/
lemma construct2 (hA : ArcsOK2 U S E A) (hSU : S ⊆ U) {X : Finset ℕ} (hX : IsVertexCover S E X)
    (h : ℕ) :
    ∃ r, IsRanking (Call U) r ∧ back A r ≤ X.card ∧ (h ∈ X → r.head? = some (vp h)) := by
  classical
  have hXS := hX.1
  obtain ⟨l1, hl1n, hl1m, hl1h⟩ := exists_list_head (X ∪ (U \ S)) h
  let L1 := l1.map vp
  let L2 := (S \ X).toList.map vx
  let L3 := (S \ X).toList.map vp
  let L4 := (X ∪ (U \ S)).toList.map vx
  let r := L1 ++ (L2 ++ (L3 ++ L4))
  have m1 : ∀ c, c ∈ L1 ↔ ∃ v, (v ∈ X ∨ (v ∈ U ∧ v ∉ S)) ∧ c = vp v := by
    intro c; simp only [L1, List.mem_map, hl1m, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m2 : ∀ c, c ∈ L2 ↔ ∃ v, (v ∈ S ∧ v ∉ X) ∧ c = vx v := by
    intro c; simp only [L2, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m3 : ∀ c, c ∈ L3 ↔ ∃ v, (v ∈ S ∧ v ∉ X) ∧ c = vp v := by
    intro c; simp only [L3, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m4 : ∀ c, c ∈ L4 ↔ ∃ v, (v ∈ X ∨ (v ∈ U ∧ v ∉ S)) ∧ c = vx v := by
    intro c; simp only [L4, List.mem_map, Finset.mem_toList, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have vp_inj' : Function.Injective vp := fun a b h => vp_inj.1 h
  have vx_inj' : Function.Injective vx := fun a b h => vx_inj.1 h
  have n1 : L1.Nodup := hl1n.map vp_inj'
  have n2 : L2.Nodup := (Finset.nodup_toList _).map vx_inj'
  have n3 : L3.Nodup := (Finset.nodup_toList _).map vp_inj'
  have n4 : L4.Nodup := (Finset.nodup_toList _).map vx_inj'
  -- disjointness facts
  have d34 : ∀ c ∈ L4, c ∉ L3 := by
    intro c h4 h3; obtain ⟨v, -, rfl⟩ := (m4 c).1 h4; obtain ⟨w, -, hw⟩ := (m3 _).1 h3
    exact vx_ne_vp _ _ hw
  have d2 : ∀ c ∈ L3 ++ L4, c ∉ L2 := by
    intro c hc h2; obtain ⟨v, hv, rfl⟩ := (m2 c).1 h2
    rcases List.mem_append.1 hc with h3 | h4
    · obtain ⟨w, -, hw⟩ := (m3 _).1 h3; exact vx_ne_vp _ _ hw
    · obtain ⟨w, hw, hw'⟩ := (m4 _).1 h4; rw [vx_inj] at hw'; subst hw'
      rcases hw with hw | hw
      · exact hv.2 hw
      · exact hw.2 hv.1
  have d1 : ∀ c ∈ L2 ++ (L3 ++ L4), c ∉ L1 := by
    intro c hc h1; obtain ⟨v, hv, rfl⟩ := (m1 c).1 h1
    rcases List.mem_append.1 hc with h2 | hc
    · obtain ⟨w, -, hw⟩ := (m2 _).1 h2; exact vx_ne_vp _ _ hw.symm
    rcases List.mem_append.1 hc with h3 | h4
    · obtain ⟨w, hw, hw'⟩ := (m3 _).1 h3; rw [vp_inj] at hw'; subst hw'
      rcases hv with hv | hv
      · exact hw.2 hv
      · exact hv.2 hw.1
    · obtain ⟨w, -, hw⟩ := (m4 _).1 h4; exact vx_ne_vp _ _ hw.symm
  have nr : r.Nodup := by
    refine List.nodup_append.2 ⟨n1, List.nodup_append.2 ⟨n2, List.nodup_append.2 ⟨n3, n4, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb hab; subst hab; exact d34 a hb ha
    · intro a ha b hb hab; subst hab; exact d2 a hb ha
    · intro a ha b hb hab; subst hab; exact d1 a hb ha
  have memr : ∀ c, c ∈ r ↔ c ∈ Call U := by
    intro c
    simp only [r, List.mem_append, m1, m2, m3, m4, mem_Call]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · rcases hv with hv | hv
        · exact Or.inr ⟨v, hSU (hXS hv), rfl⟩
        · exact Or.inr ⟨v, hv.1, rfl⟩
      · exact Or.inl ⟨v, hSU hv.1, rfl⟩
      · exact Or.inr ⟨v, hSU hv.1, rfl⟩
      · rcases hv with hv | hv
        · exact Or.inl ⟨v, hSU (hXS hv), rfl⟩
        · exact Or.inl ⟨v, hv.1, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · by_cases hvX : v ∈ X
        · exact Or.inr (Or.inr (Or.inr ⟨v, Or.inl hvX, rfl⟩))
        · by_cases hvS : v ∈ S
          · exact Or.inr (Or.inl ⟨v, ⟨hvS, hvX⟩, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨v, Or.inr ⟨hv, hvS⟩, rfl⟩))
      · by_cases hvX : v ∈ X
        · exact Or.inl ⟨v, Or.inl hvX, rfl⟩
        · by_cases hvS : v ∈ S
          · exact Or.inr (Or.inr (Or.inl ⟨v, ⟨hvS, hvX⟩, rfl⟩))
          · exact Or.inl ⟨v, Or.inr ⟨hv, hvS⟩, rfl⟩
  have hrank : IsRanking (Call U) r := ⟨nr, by ext c; rw [List.mem_toFinset]; exact memr c⟩
  -- forward relations between segments
  have f1 : ∀ a ∈ L1, ∀ b ∈ L2 ++ (L3 ++ L4), Prefers r a b := fun a ha b hb =>
    prefers_append_cross ha hb (d1 b hb)
  have f2 : ∀ a ∈ L2, ∀ b ∈ L3 ++ L4, Prefers r a b := fun a ha b hb => by
    have ha1 : a ∉ L1 := d1 a (List.mem_append_left _ ha)
    have hb1 : b ∉ L1 := d1 b (List.mem_append_right _ hb)
    exact (prefers_append_right ha1 hb1).2 (prefers_append_cross ha hb (d2 b hb))
  have f3 : ∀ a ∈ L3, ∀ b ∈ L4, Prefers r a b := fun a ha b hb => by
    have ha1 : a ∉ L1 := d1 a (List.mem_append_right _ (List.mem_append_left _ ha))
    have hb1 : b ∉ L1 := d1 b (List.mem_append_right _ (List.mem_append_right _ hb))
    have ha2 : a ∉ L2 := d2 a (List.mem_append_left _ ha)
    have hb2 : b ∉ L2 := d2 b (List.mem_append_right _ hb)
    exact (prefers_append_right ha1 hb1).2 ((prefers_append_right ha2 hb2).2
      (prefers_append_cross ha hb (d34 b hb)))
  have hback : ∀ e ∈ A, Prefers r e.2 e.1 → e ∈ X.image fun x => (vx x, vp x) := by
    intro e he hb
    rcases hA.shape e he with ⟨v, hvU, rfl⟩ | ⟨a, haU, b, hbU, hab, rfl⟩
    · by_cases hvX : v ∈ X
      · exact Finset.mem_image.2 ⟨v, hvX, rfl⟩
      · exfalso
        have hvS : v ∈ S := hvU
        exact prefers_asymm (f2 _ ((m2 _).2 ⟨v, ⟨hvS, hvX⟩, rfl⟩) _
          (List.mem_append_left _ ((m3 _).2 ⟨v, ⟨hvS, hvX⟩, rfl⟩))) hb
    · exfalso
      by_cases hbS : b ∉ S
      · have hb4 : vx b ∈ L4 := (m4 _).2 ⟨b, Or.inr ⟨hbU, hbS⟩, rfl⟩
        by_cases haP : a ∈ X ∨ (a ∈ U ∧ a ∉ S)
        · exact prefers_asymm (f1 _ ((m1 _).2 ⟨a, haP, rfl⟩) _
            (List.mem_append_right _ (List.mem_append_right _ hb4))) hb
        · push Not at haP
          exact prefers_asymm (f3 _ ((m3 _).2 ⟨a, ⟨haP.2 haU, haP.1⟩, rfl⟩) _ hb4) hb
      push Not at hbS
      have hbseg : vx b ∈ L2 ++ (L3 ++ L4) := by
        by_cases hbX : b ∈ X
        · exact List.mem_append_right _ (List.mem_append_right _ ((m4 _).2 ⟨b, Or.inl hbX, rfl⟩))
        · exact List.mem_append_left _ ((m2 _).2 ⟨b, ⟨hbS, hbX⟩, rfl⟩)
      by_cases haP : a ∈ X ∨ (a ∈ U ∧ a ∉ S)
      · exact prefers_asymm (f1 _ ((m1 _).2 ⟨a, haP, rfl⟩) _ hbseg) hb
      · push Not at haP
        have haS : a ∈ S := haP.2 haU
        have hbX : b ∈ X := by
          rcases hab with hab | hab
          · exact (hX.2 _ hab haS hbS).resolve_left haP.1
          · exact (hX.2 _ hab hbS haS).resolve_right haP.1
        exact prefers_asymm (f3 _ ((m3 _).2 ⟨a, ⟨haS, haP.1⟩, rfl⟩) _ ((m4 _).2 ⟨b, Or.inl hbX, rfl⟩)) hb
  refine ⟨r, hrank, ?_, ?_⟩
  · have hsub : (A.filter fun e => decide (Prefers r e.2 e.1)).toFinset ⊆
        X.image fun x => (vx x, vp x) := by
      intro e he
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      exact hback e he.1 he.2
    calc back A r = (A.filter fun e => decide (Prefers r e.2 e.1)).toFinset.card := by
          rw [back, List.toFinset_card_of_nodup (hA.nodup.filter _)]
      _ ≤ (X.image fun x => (vx x, vp x)).card := Finset.card_le_card hsub
      _ ≤ X.card := Finset.card_image_le
  · intro hhX
    have : l1.head? = some h := hl1h (Finset.mem_union_left _ hhX)
    cases l1 with
    | nil => simp at this
    | cons c t =>
      simp at this
      subst this
      rfl

theorem minVC_iff2 (hA : ArcsOK2 U S E A) (hE : Loopless E) (hSU : S ⊆ U) {h : ℕ} (hh : h ∈ S) :
    InMinVertexCover S E h ↔ ∃ r, IsRanking (Call U) r ∧ r.head? = some (vp h) ∧
      ∀ r', IsRanking (Call U) r' → back A r ≤ back A r' := by
  constructor
  · rintro ⟨X, hX, hhX, hmin⟩
    obtain ⟨r, hr, hb, hhead⟩ := construct2 hA hSU hX h
    refine ⟨r, hr, hhead hhX, fun r' hr' => ?_⟩
    obtain ⟨Y, hY, hYc, -⟩ := extract2 hA hE hSU hr' h
    exact hb.trans ((hmin Y hY).trans hYc)
  · rintro ⟨r, hr, hhead, hopt⟩
    obtain ⟨X, hX, hXc, hXh⟩ := extract2 hA hE hSU hr h
    refine ⟨X, hX, hXh hhead hh, fun Y hY => ?_⟩
    obtain ⟨r', hr', hb', -⟩ := construct2 hA hSU hY h
    exact hXc.trans ((hopt r' hr').trans hb')

end

end VHC.KemP


namespace VHC.KemP
open VHC.Kem

section
variable {V V' : List ℕ} {E : List (ℕ × ℕ)}

lemma mem_cands {c : ℕ} : c ∈ cands V V' ↔
    (∃ v, v ∈ V ++ V' ∧ c = vx v) ∨ ∃ v, v ∈ V ++ V' ∧ c = vp v := by
  simp only [cands, List.mem_dedup, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

lemma cands_toFinset : (cands V V').toFinset = Call (V ++ V').toFinset := by
  ext c; rw [List.mem_toFinset, mem_cands, mem_Call]; simp

lemma mem_edgeArcs {e : ℕ × ℕ} (he : e ∈ edgeArcs V V' E) :
    ∃ a ∈ (V ++ V').toFinset, ∃ b ∈ (V ++ V').toFinset, ((a, b) ∈ E ∨ (b, a) ∈ E) ∧
      e = (vp a, vx b) := by
  simp only [edgeArcs, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq] at he
  obtain ⟨⟨e', he', rfl | rfl⟩, h1, h2⟩ := he
  · have ha : e'.1 ∈ V ++ V' := by
      rcases mem_cands.1 h1 with ⟨w, -, hw⟩ | ⟨w, hw, hw'⟩
      · exact absurd hw (vp_ne_vx _ _)
      · rw [vp_inj] at hw'; rw [hw']; exact hw
    have hb : e'.2 ∈ V ++ V' := by
      rcases mem_cands.1 h2 with ⟨w, hw, hw'⟩ | ⟨w, -, hw⟩
      · rw [vx_inj] at hw'; rw [hw']; exact hw
      · exact absurd hw (vx_ne_vp _ _)
    exact ⟨_, List.mem_toFinset.2 ha, _, List.mem_toFinset.2 hb, Or.inl he', rfl⟩
  · have ha : e'.2 ∈ V ++ V' := by
      rcases mem_cands.1 h1 with ⟨w, -, hw⟩ | ⟨w, hw, hw'⟩
      · exact absurd hw (vp_ne_vx _ _)
      · rw [vp_inj] at hw'; rw [hw']; exact hw
    have hb : e'.1 ∈ V ++ V' := by
      rcases mem_cands.1 h2 with ⟨w, hw, hw'⟩ | ⟨w, -, hw⟩
      · rw [vx_inj] at hw'; rw [hw']; exact hw
      · exact absurd hw (vx_ne_vp _ _)
    exact ⟨_, List.mem_toFinset.2 ha, _, List.mem_toFinset.2 hb, Or.inr he', rfl⟩

lemma mem_regArcs {e : ℕ × ℕ} : e ∈ regArcs V V' E ↔
    (∃ v ∈ V, e = (vx v, vp v)) ∨ e ∈ edgeArcs V V' E := by
  simp only [regArcs, List.mem_dedup, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨v, hv, rfl⟩ | h)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr h
  · rintro (⟨v, hv, rfl⟩ | h)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr h

lemma mem_unregArcs {e : ℕ × ℕ} : e ∈ unregArcs V V' ↔ ∃ v, (v ∈ V' ∧ v ∉ V) ∧ e = (vx v, vp v) := by
  simp only [unregArcs, List.mem_dedup, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

lemma edgeArc_mem {e : ℕ × ℕ} (he : e ∈ E) (h1 : e.1 ∈ V ++ V') (h2 : e.2 ∈ V ++ V') :
    (vp e.1, vx e.2) ∈ edgeArcs V V' E ∧ (vp e.2, vx e.1) ∈ edgeArcs V V' E := by
  have c1 : ∀ v ∈ V ++ V', vp v ∈ cands V V' := fun v hv => mem_cands.2 (Or.inr ⟨v, hv, rfl⟩)
  have c2 : ∀ v ∈ V ++ V', vx v ∈ cands V V' := fun v hv => mem_cands.2 (Or.inl ⟨v, hv, rfl⟩)
  simp only [edgeArcs, List.mem_filter, List.mem_flatMap, List.mem_cons, decide_eq_true_eq]
  exact ⟨⟨⟨e, he, Or.inl rfl⟩, c1 _ h1, c2 _ h2⟩, ⟨⟨e, he, Or.inr (Or.inl rfl)⟩, c1 _ h2, c2 _ h1⟩⟩

/-- The arcs of the registered voters together with a sublist of unregistered arcs. -/
lemma arcsOK2 {A' : List (ℕ × ℕ)} (hA' : A'.Sublist (unregArcs V V')) :
    ArcsOK2 (V ++ V').toFinset (V.toFinset ∪ (A'.map fun e => e.1 / 2).toFinset) E
      (regArcs V V' E ++ A') where
  nodup := by
    refine List.nodup_append.2 ⟨List.nodup_dedup _, (List.nodup_dedup _).sublist hA', ?_⟩
    intro a ha b hb hab; subst hab
    obtain ⟨v, ⟨-, hvV⟩, rfl⟩ := mem_unregArcs.1 (hA'.subset hb)
    rcases mem_regArcs.1 ha with ⟨w, hw, hw'⟩ | he
    · simp at hw'; subst hw'; exact hvV hw
    · obtain ⟨_, -, _, -, -, he⟩ := mem_edgeArcs he
      simp at he
  shape := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · rcases mem_regArcs.1 he with ⟨v, hv, rfl⟩ | he
      · exact Or.inl ⟨v, Finset.mem_union_left _ (List.mem_toFinset.2 hv), rfl⟩
      · exact Or.inr (mem_edgeArcs he)
    · obtain ⟨v, -, rfl⟩ := mem_unregArcs.1 (hA'.subset he)
      refine Or.inl ⟨v, Finset.mem_union_right _ ?_, rfl⟩
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨_, he, by simp⟩
  vv := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact List.mem_append_left _ (mem_regArcs.2 (Or.inl ⟨v, List.mem_toFinset.1 hv, rfl⟩))
    · simp only [List.mem_toFinset, List.mem_map] at hv
      obtain ⟨e, he, rfl⟩ := hv
      obtain ⟨w, -, rfl⟩ := mem_unregArcs.1 (hA'.subset he)
      simpa using List.mem_append_right _ he
  ee := by
    intro e he h1 h2
    rw [List.mem_toFinset] at h1 h2
    obtain ⟨a1, a2⟩ := edgeArc_mem he h1 h2
    exact ⟨List.mem_append_left _ (mem_regArcs.2 (Or.inr a1)),
      List.mem_append_left _ (mem_regArcs.2 (Or.inr a2))⟩

lemma arcs_ne' {A' : List (ℕ × ℕ)} (hA' : A'.Sublist (unregArcs V V')) :
    ∀ e ∈ regArcs V V' E ++ A', e.1 ≠ e.2 := by
  intro e he
  rcases (arcsOK2 (E := E) hA').shape e he with ⟨v, -, rfl⟩ | ⟨a, -, b, -, -, rfl⟩ <;> simp

end

/-- **Correctness of Vertex-Cover-Member-Add → Kemeny′-CCAV.** -/
theorem kp_correct_aux (x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ) :
    CCAV false KemenyWinner (kpInst x) ↔ VCMemberAdd x := by
  classical
  obtain ⟨V, V', E, k, h⟩ := x
  simp only [kpInst]
  split_ifs with hv
  · obtain ⟨hE, hhV⟩ := hv
    show (vp h ∈ cands V V' ∧
        (if false = true then CompleteVotes (cands V V').toFinset
            ((regArcs V V' E).map vote ++ (unregArcs V V').map vote)
          else ∀ v ∈ (regArcs V V' E).map vote ++ (unregArcs V V').map vote,
            v.Nodup ∧ v.toFinset ⊆ (cands V V').toFinset) ∧
        ∃ U', U'.Sublist ((unregArcs V V').map vote) ∧ U'.length ≤ k ∧
          KemenyWinner (cands V V').toFinset ((regArcs V V' E).map vote ++ U') (vp h)) ↔
      (Loopless E ∧ h ∈ V ∧ ∃ W : Finset ℕ, W ⊆ V'.toFinset ∧ W.card ≤ k ∧
        InMinVertexCover (V.toFinset ∪ W) E h)
    rw [if_neg Bool.false_ne_true]
    have hU : (V ++ V').toFinset = (V ++ V').toFinset := rfl
    -- Kemeny winners ↔ optimal rankings, for a sublist `A'` of unregistered arcs
    have key : ∀ A' : List (ℕ × ℕ), A'.Sublist (unregArcs V V') →
        (KemenyWinner (cands V V').toFinset ((regArcs V V' E).map vote ++ A'.map vote) (vp h) ↔
          InMinVertexCover (V.toFinset ∪ (A'.map fun e => e.1 / 2).toFinset) E h) := by
      intro A' hA'
      have hSU : V.toFinset ∪ (A'.map fun e => e.1 / 2).toFinset ⊆ (V ++ V').toFinset := by
        intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · simp only [List.mem_toFinset] at hv ⊢; exact List.mem_append_left _ hv
        · simp only [List.mem_toFinset, List.mem_map] at hv ⊢
          obtain ⟨e, he, rfl⟩ := hv
          obtain ⟨w, ⟨hw, -⟩, rfl⟩ := mem_unregArcs.1 (hA'.subset he)
          simpa using List.mem_append_right _ hw
      rw [minVC_iff2 (arcsOK2 hA') hE hSU (Finset.mem_union_left _ (List.mem_toFinset.2 hhV)),
        ← List.map_append, cands_toFinset]
      unfold KemenyWinner
      have hsc : ∀ r, IsRanking (Call (V ++ V').toFinset) r →
          kemenyScore ((regArcs V V' E ++ A').map vote) r = back (regArcs V V' E ++ A') r :=
        fun r hr => score_eq_back _ (arcs_ne' hA') hr.1
      constructor
      · rintro ⟨r, hr, hh, hopt⟩
        exact ⟨r, hr, hh, fun r' hr' => by rw [← hsc r hr, ← hsc r' hr']; exact hopt r' hr'⟩
      · rintro ⟨r, hr, hh, hopt⟩
        exact ⟨r, hr, hh, fun r' hr' => by rw [hsc r hr, hsc r' hr']; exact hopt r' hr'⟩
    constructor
    · rintro ⟨-, -, U', hU', hk, hK⟩
      obtain ⟨A', hA', rfl⟩ := List.sublist_map_iff.1 hU'
      refine ⟨hE, hhV, (A'.map fun e => e.1 / 2).toFinset, ?_, ?_, ?_⟩
      rotate_left 2
      · exact (key A' hA').1 hK
      · intro v hv
        simp only [List.mem_toFinset, List.mem_map] at hv ⊢
        obtain ⟨e, he, rfl⟩ := hv
        obtain ⟨w, ⟨hw, -⟩, rfl⟩ := mem_unregArcs.1 (hA'.subset he)
        simpa using hw
      · rw [List.length_map] at hk
        exact (List.toFinset_card_le _).trans (by simpa using hk)
    · rintro ⟨-, -, W, hW, hk, hM⟩
      let A' := (unregArcs V V').filter fun e => decide (e.1 / 2 ∈ W)
      have hA' : A'.Sublist (unregArcs V V') := List.filter_sublist
      have hS : V.toFinset ∪ (A'.map fun e => e.1 / 2).toFinset = V.toFinset ∪ W := by
        ext v
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, A', List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro (hv | ⟨e, ⟨-, he⟩, rfl⟩)
          · exact Or.inl hv
          · exact Or.inr he
        · rintro (hv | hv)
          · exact Or.inl hv
          · by_cases hvV : v ∈ V
            · exact Or.inl hvV
            · refine Or.inr ⟨(vx v, vp v), ⟨mem_unregArcs.2 ⟨v, ⟨?_, hvV⟩, rfl⟩, by simpa using hv⟩,
                by simp⟩
              simpa using hW hv
      refine ⟨mem_cands.2 (Or.inr ⟨h, List.mem_append_left _ hhV, rfl⟩), ?_, A'.map vote,
        hA'.map _, ?_, ?_⟩
      · intro v hv
        simp only [← List.map_append, List.mem_map] at hv
        obtain ⟨e, he, rfl⟩ := hv
        have hne : e.1 ≠ e.2 := arcs_ne' (E := E) (List.Sublist.refl _) e he
        have hmem : e.1 ∈ cands V V' ∧ e.2 ∈ cands V V' := by
          rcases List.mem_append.1 he with he | he
          · rcases mem_regArcs.1 he with ⟨w, hw, rfl⟩ | he
            · exact ⟨mem_cands.2 (Or.inl ⟨w, List.mem_append_left _ hw, rfl⟩),
                mem_cands.2 (Or.inr ⟨w, List.mem_append_left _ hw, rfl⟩)⟩
            · simp only [edgeArcs, List.mem_filter, decide_eq_true_eq] at he; exact he.2
          · obtain ⟨w, ⟨hw, -⟩, rfl⟩ := mem_unregArcs.1 he
            exact ⟨mem_cands.2 (Or.inl ⟨w, List.mem_append_right _ hw, rfl⟩),
              mem_cands.2 (Or.inr ⟨w, List.mem_append_right _ hw, rfl⟩)⟩
        refine ⟨by simp [vote, hne], ?_⟩
        intro c hc
        simp only [vote, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
        rcases hc with rfl | rfl
        · exact hmem.1
        · exact hmem.2
      · rw [List.length_map]
        have hnd : A'.Nodup := (List.nodup_dedup _).sublist hA'
        have hsub : A'.toFinset ⊆ W.image fun v => (vx v, vp v) := by
          intro e he
          simp only [List.mem_toFinset, A', List.mem_filter, decide_eq_true_eq] at he
          obtain ⟨he, hW'⟩ := he
          obtain ⟨w, -, rfl⟩ := mem_unregArcs.1 he
          exact Finset.mem_image.2 ⟨w, by simpa using hW', rfl⟩
        calc A'.length = A'.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (W.image fun v => (vx v, vp v)).card := Finset.card_le_card hsub
          _ ≤ W.card := Finset.card_image_le
          _ ≤ k := hk
      · rw [key A' hA', hS]; exact hM
  · show ((0 : ℕ) ∈ ([] : List ℕ) ∧ _) ↔ (Loopless E ∧ h ∈ V ∧ _)
    simp only [List.not_mem_nil, false_and, false_iff]
    rintro ⟨hE, hhV, -⟩
    exact hv ⟨hE, hhV⟩

end VHC.KemP

theorem solution (x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ) :
    VHC.CCAV false VHC.KemenyWinner (VHC.KemP.kpInst x) ↔ VHC.VCMemberAdd x :=
  VHC.KemP.kp_correct_aux x
