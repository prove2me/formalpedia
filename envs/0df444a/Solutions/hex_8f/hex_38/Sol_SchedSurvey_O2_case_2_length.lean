-- Prove2me | solution 1 for SchedSurvey.O2.case_2_length
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:37:21.546241+00:00
-- url     : https://prove2.me/submissions/27b8b68e-ae70-44b9-9ca6-a453e272aa05

import Mathlib
import Definitions.hex_31.hex_a0.Def_SchedSurvey_O2_Model

namespace SchedSurvey.O2

lemma cs_nil {n : ℕ} (p : Fin n → ℝ) (j : Fin n) : contigStart p [] j = 0 := by
  simp [contigStart]

lemma cs_cons {n : ℕ} (p : Fin n → ℝ) (x : Fin n) (L : List (Fin n)) (j : Fin n) :
    contigStart p (x :: L) j = if x = j then 0 else p x + contigStart p L j := by
  unfold contigStart
  by_cases h : x = j
  · simp [List.takeWhile_cons, h]
  · simp [List.takeWhile_cons, h]

lemma cs_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (L : List (Fin n)) (j : Fin n) :
    0 ≤ contigStart p L j := by
  induction L with
  | nil => simp [cs_nil]
  | cons x L ih =>
    rw [cs_cons]; split_ifs
    · exact le_refl 0
    · linarith [hp x]

lemma cs_le_sum {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (L : List (Fin n)) (j : Fin n)
    (hj : j ∈ L) : contigStart p L j + p j ≤ (L.map p).sum := by
  induction L with
  | nil => simp at hj
  | cons x L ih =>
    rw [cs_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · subst h
      have : 0 ≤ (L.map p).sum := List.sum_nonneg (by simp; intro y _; exact hp y)
      linarith
    · have hj' : j ∈ L := by
        rcases List.mem_cons.mp hj with h' | h'
        · exact absurd h'.symm h
        · exact h'
      linarith [ih hj']

lemma cs_disjoint {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (L : List (Fin n))
    (hL : L.Nodup) (j k : Fin n) (hj : j ∈ L) (hk : k ∈ L) (hjk : j ≠ k) :
    contigStart p L j + p j ≤ contigStart p L k ∨ contigStart p L k + p k ≤ contigStart p L j := by
  induction L with
  | nil => simp at hj
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    rw [cs_cons, cs_cons]
    by_cases hxj : x = j
    · subst hxj
      left
      rw [if_pos rfl, if_neg hjk]
      linarith [cs_nonneg p hp L k]
    · by_cases hxk : x = k
      · subst hxk
        right
        rw [if_pos rfl, if_neg hxj]
        linarith [cs_nonneg p hp L j]
      · rw [if_neg hxj, if_neg hxk]
        have hj' : j ∈ L := by
          rcases List.mem_cons.mp hj with h' | h'
          · exact absurd h'.symm hxj
          · exact h'
        have hk' : k ∈ L := by
          rcases List.mem_cons.mp hk with h' | h'
          · exact absurd h'.symm hxk
          · exact h'
        rcases ih hL.2 hj' hk' with h | h
        · left; linarith
        · right; linarith

lemma cs_append_notmem {n : ℕ} (p : Fin n → ℝ) (L₁ L₂ : List (Fin n)) (j : Fin n)
    (hj : j ∉ L₁) : contigStart p (L₁ ++ L₂) j = (L₁.map p).sum + contigStart p L₂ j := by
  induction L₁ with
  | nil => simp
  | cons x L ih =>
    rw [List.cons_append, cs_cons, if_neg (fun (h : x = j) => hj (h ▸ List.mem_cons_self)),
      ih (fun h => hj (List.mem_cons_of_mem _ h))]
    simp; ring

lemma cs_append_mem {n : ℕ} (p : Fin n → ℝ) (L₁ L₂ : List (Fin n)) (j : Fin n)
    (hj : j ∈ L₁) : contigStart p (L₁ ++ L₂) j = contigStart p L₁ j := by
  induction L₁ with
  | nil => simp at hj
  | cons x L ih =>
    rw [List.cons_append, cs_cons, cs_cons]
    split_ifs with h
    · rfl
    · have hj' : j ∈ L := by
        rcases List.mem_cons.mp hj with h' | h'
        · exact absurd h'.symm h
        · exact h'
      rw [ih hj']

lemma cs_mono {n : ℕ} (p q : Fin n → ℝ) (L : List (Fin n)) (hpq : ∀ x ∈ L, p x ≤ q x)
    (j : Fin n) : contigStart p L j ≤ contigStart q L j := by
  induction L with
  | nil => simp [cs_nil]
  | cons x L ih =>
    rw [cs_cons, cs_cons]
    split_ifs
    · exact le_refl 0
    · have := hpq x List.mem_cons_self
      have := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
      linarith

/-- left staircase block -/
lemma left_block {n : ℕ} (a b : Fin n → ℝ) (l : Fin n) (LB : List (Fin n))
    (hLB : ∀ x ∈ LB, a x ≤ b x ∧ a x ≤ b l) (j : Fin n) (hj : j ∈ l :: LB) :
    contigStart a (l :: LB) j + a j ≤ a l + contigStart b (l :: LB) j := by
  rw [cs_cons, cs_cons]
  split_ifs with h
  · subst h; simp
  · have hj' : j ∈ LB := by
      rcases List.mem_cons.mp hj with h' | h'
      · exact absurd h'.symm h
      · exact h'
    have h1 := cs_mono a b LB (fun x hx => (hLB x hx).1) j
    have h2 := (hLB j hj').2
    linarith

lemma right_aux {n : ℕ} (a b : Fin n → ℝ) (r : Fin n) (LA : List (Fin n))
    (hLA : ∀ x ∈ LA, b x ≤ a x) :
    a r ≤ ((LA ++ [r]).map a).sum - ((LA ++ [r]).map b).sum + b r := by
  induction LA with
  | nil => simp
  | cons x L ih =>
    have := hLA x List.mem_cons_self
    have := ih (fun y hy => hLA y (List.mem_cons_of_mem _ hy))
    simp only [List.cons_append, List.map_cons, List.sum_cons] at *
    linarith

/-- right staircase block -/
lemma right_block {n : ℕ} (a b : Fin n → ℝ) (r : Fin n) (LA : List (Fin n))
    (hLA : ∀ x ∈ LA, b x ≤ a x ∧ b x ≤ a r) (j : Fin n) (hj : j ∈ LA ++ [r]) :
    contigStart a (LA ++ [r]) j + a j ≤
      ((LA ++ [r]).map a).sum - ((LA ++ [r]).map b).sum + b r + contigStart b (LA ++ [r]) j := by
  induction LA with
  | nil =>
    simp at hj; subst hj
    simp [cs_cons]
  | cons x L ih =>
    have hx := hLA x List.mem_cons_self
    have hL : ∀ y ∈ L, b y ≤ a y ∧ b y ≤ a r := fun y hy => hLA y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append] at hj ⊢
    rw [cs_cons, cs_cons]
    simp only [List.map_cons, List.sum_cons]
    split_ifs with h
    · subst h
      have := right_aux a b r L (fun y hy => (hL y hy).1)
      linarith [hx.2]
    · have hj' : j ∈ L ++ [r] := by
        rcases List.mem_cons.mp hj with h' | h'
        · exact absurd h'.symm h
        · exact h'
      have := ih hL hj'
      linarith

/-- the combined schedule of Fig. 5.2 -/
lemma combined {n : ℕ} (a b : Fin n → ℝ) (r l : Fin n) (LA LB : List (Fin n))
    (hLB : ∀ x ∈ LB, a x ≤ b x ∧ a x ≤ b l) (hLA : ∀ x ∈ LA, b x ≤ a x ∧ b x ≤ a r)
    (D : ℝ)
    (hD : D = ((l :: LB ++ (LA ++ [r])).map a).sum + b r - ((l :: LB ++ (LA ++ [r])).map b).sum)
    (hDl : a l ≤ D) (j : Fin n) (hj : j ∈ l :: LB ++ (LA ++ [r])) :
    contigStart a (l :: LB ++ (LA ++ [r])) j + a j ≤ D + contigStart b (l :: LB ++ (LA ++ [r])) j := by
  by_cases hjl : j ∈ l :: LB
  · rw [cs_append_mem _ _ _ _ hjl, cs_append_mem _ _ _ _ hjl]
    have := left_block a b l LB hLB j hjl
    linarith
  · rw [cs_append_notmem _ _ _ _ hjl, cs_append_notmem _ _ _ _ hjl]
    have hj' : j ∈ LA ++ [r] := by
      rcases List.mem_append.mp hj with h | h
      · exact absurd h hjl
      · exact h
    have := right_block a b r LA hLA j hj'
    rw [hD]
    simp only [List.map_append, List.sum_append] at this ⊢
    linarith


lemma noOverlap_shift (c x p y q : ℝ) (h : x + p ≤ y ∨ y + q ≤ x) :
    NoOverlap (c + x) p (c + y) q := by
  unfold NoOverlap
  rcases h with h | h
  · left; linarith
  · right; linarith

lemma feasible_block {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (L : List (Fin n)) (hL : L.Nodup) (c : ℝ) (hc : 0 ≤ c)
    (hjob : ∀ j ∈ L, contigStart a L j + a j ≤ c + contigStart b L j) :
    IsFeasibleOn L.toFinset a b ⟨contigStart a L, fun j => c + contigStart b L j⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j _
    exact ⟨cs_nonneg a ha L j, by linarith [cs_nonneg b hb L j]⟩
  · intro j hj k hk hjk
    rw [List.mem_toFinset] at hj hk
    exact cs_disjoint a ha L hL j k hj hk hjk
  · intro j hj k hk hjk
    rw [List.mem_toFinset] at hj hk
    exact noOverlap_shift c _ _ _ _ (cs_disjoint b hb L hL j k hj hk hjk)
  · intro j hj
    rw [List.mem_toFinset] at hj
    left
    exact hjob j hj


lemma list_cover_gen {n : ℕ} (Q : Fin n → Prop) (r l : Fin n) (hrl : r ≠ l)
    (LA LB : List (Fin n)) (hLA : LA.Nodup) (hLB : LB.Nodup)
    (hLAmem : ∀ j, j ∈ LA ↔ (Q j ∧ j ≠ r ∧ j ≠ l))
    (hLBmem : ∀ j, j ∈ LB ↔ (¬ Q j ∧ j ≠ r ∧ j ≠ l)) :
    (l :: LB ++ (LA ++ [r])).Nodup ∧ ∀ j, j ∈ l :: LB ++ (LA ++ [r]) := by
  classical
  constructor
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_cons]; exact ⟨fun h => ((hLBmem l).mp h).2.2 rfl, hLB⟩
    · rw [List.nodup_append]
      refine ⟨hLA, List.nodup_singleton r, ?_⟩
      intro x hx y hy
      simp at hy; subst hy
      intro h; subst h
      exact ((hLAmem x).mp hx).2.1 rfl
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_cons.mp hx with h | h
      · subst h
        rcases List.mem_append.mp hy with h' | h'
        · exact ((hLAmem x).mp h').2.2 rfl
        · simp at h'; exact hrl h'.symm
      · have h1 := (hLBmem x).mp h
        rcases List.mem_append.mp hy with h' | h'
        · have h2 := (hLAmem x).mp h'
          exact h1.1 h2.1
        · simp at h'; exact h1.2.1 h'
  · intro j
    by_cases hj1 : j = l
    · subst hj1; simp
    · by_cases hj2 : j = r
      · subst hj2; simp
      · by_cases h : Q j
        · have := (hLAmem j).mpr ⟨h, hj2, hj1⟩
          simp [this]
        · have := (hLBmem j).mpr ⟨h, hj2, hj1⟩
          simp [this]

lemma list_cover {n : ℕ} (a b : Fin n → ℝ) (r l : Fin n) (hrl : r ≠ l)
    (LA LB : List (Fin n)) (hLA : LA.Nodup) (hLB : LB.Nodup)
    (hLAmem : ∀ j, j ∈ LA ↔ (b j ≤ a j ∧ j ≠ r ∧ j ≠ l))
    (hLBmem : ∀ j, j ∈ LB ↔ (a j < b j ∧ j ≠ r ∧ j ≠ l)) :
    (l :: LB ++ (LA ++ [r])).Nodup ∧ ∀ j, j ∈ l :: LB ++ (LA ++ [r]) :=
  list_cover_gen (fun j => b j ≤ a j) r l hrl LA LB hLA hLB hLAmem
    (fun j => by rw [hLBmem j, not_le])

lemma sum_cover {n : ℕ} (p : Fin n → ℝ) (L : List (Fin n)) (hL : L.Nodup) (hcov : ∀ j, j ∈ L) :
    (L.map p).sum = ∑ j, p j := by
  rw [← List.sum_toFinset p hL]
  congr 1
  ext j; simp [hcov j]

end SchedSurvey.O2

namespace SchedSurvey.O2

/-- The schedule of Figs. 5.3/5.4: `J_r` first on `M₂`, last on `M₁`. -/
lemma master {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (r l : Fin n) (LA LB : List (Fin n))
    (hB : ∀ x ∈ LB, a x ≤ b x ∧ a x ≤ b l) (hA : ∀ x ∈ LA, b x ≤ a x ∧ b x ≤ a r)
    (hnd : (l :: LB ++ (LA ++ [r])).Nodup) (hcov : ∀ j, j ∈ l :: LB ++ (LA ++ [r]))
    (h52 : T₂ b - b r ≤ T₁ a - a l) :
    ∃ S : Schedule n, IsFeasible a b S ∧
      CompletesBy a b S (max (T₁ a) (max (T₂ b) (a r + b r))) := by
  classical
  set L := l :: LB ++ (LA ++ [r]) with hLdef
  set L' := l :: LB ++ LA with hL'def
  have hLL' : L = L' ++ [r] := by simp [hLdef, hL'def]
  have hT1 : (L.map a).sum = T₁ a := sum_cover a L hnd hcov
  have hT2 : (L.map b).sum = T₂ b := sum_cover b L hnd hcov
  have hT1' : (L'.map a).sum = T₁ a - a r := by
    rw [hLL', List.map_append, List.sum_append] at hT1; simp at hT1; linarith
  have hT2' : (L'.map b).sum = T₂ b - b r := by
    rw [hLL', List.map_append, List.sum_append] at hT2; simp at hT2; linarith
  have hmemL' : ∀ j, j ≠ r → j ∈ L' := by
    intro j hj
    have := hcov j
    rw [hLL', List.mem_append] at this
    rcases this with h | h
    · exact h
    · simp at h; exact absurd h hj
  have hcsa : ∀ j, j ≠ r → contigStart a L j = contigStart a L' j := by
    intro j hj; rw [hLL', cs_append_mem _ _ _ _ (hmemL' j hj)]
  have hcsb : ∀ j, j ≠ r → contigStart b L j = contigStart b L' j := by
    intro j hj; rw [hLL', cs_append_mem _ _ _ _ (hmemL' j hj)]
  set D := T₁ a + b r - T₂ b with hD
  set E := max D (b r) with hE
  have hDl : a l ≤ D := by linarith
  have hjob : ∀ j ∈ L, contigStart a L j + a j ≤ D + contigStart b L j :=
    fun j hj => combined a b r l LA LB hB hA _ (by rw [hT1, hT2]) hDl j hj
  have hend : ∀ j, j ≠ r → contigStart a L j + a j ≤ T₁ a - a r := by
    intro j hj
    rw [hcsa j hj, ← hT1']
    exact cs_le_sum a ha L' j (hmemL' j hj)
  have hendb : ∀ j, j ≠ r → contigStart b L j + b j ≤ T₂ b - b r := by
    intro j hj
    rw [hcsb j hj, ← hT2']
    exact cs_le_sum b hb L' j (hmemL' j hj)
  have hbr : b r ≤ T₂ b := by
    unfold T₂; exact Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ r)
  have hEb : b r ≤ E := le_max_right _ _
  have hED : D ≤ E := le_max_left _ _
  let S : Schedule n :=
    ⟨fun j => if j = r then max (T₁ a - a r) (b r) else contigStart a L j,
     fun j => if j = r then 0 else E + contigStart b L j⟩
  refine ⟨S, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j _
    by_cases hj : j = r
    · simp only [S, if_pos hj]
      exact ⟨le_trans (hb r) (le_max_right _ _), le_refl 0⟩
    · simp only [S, if_neg hj]
      exact ⟨cs_nonneg a ha L j, by linarith [cs_nonneg b hb L j, hb r]⟩
  · intro j _ k _ hjk
    simp only [S]
    by_cases hj : j = r
    · have hk : k ≠ r := fun h => hjk (hj.trans h.symm)
      rw [if_pos hj, if_neg hk]
      right
      have := hend k hk
      linarith [le_max_left (T₁ a - a r) (b r)]
    · by_cases hk : k = r
      · rw [if_neg hj, if_pos hk]
        left
        have := hend j hj
        linarith [le_max_left (T₁ a - a r) (b r)]
      · rw [if_neg hj, if_neg hk]
        exact cs_disjoint a ha L hnd j k (hcov j) (hcov k) hjk
  · intro j _ k _ hjk
    simp only [S]
    by_cases hj : j = r
    · have hk : k ≠ r := fun h => hjk (hj.trans h.symm)
      rw [if_pos hj, if_neg hk]
      left
      rw [hj]
      linarith [cs_nonneg b hb L k]
    · by_cases hk : k = r
      · rw [if_neg hj, if_pos hk]
        right
        rw [hk]
        linarith [cs_nonneg b hb L j]
      · rw [if_neg hj, if_neg hk]
        exact noOverlap_shift E _ _ _ _ (cs_disjoint b hb L hnd j k (hcov j) (hcov k) hjk)
  · intro j _
    simp only [S]
    by_cases hj : j = r
    · rw [if_pos hj, if_pos hj]
      right
      rw [hj]
      linarith [le_max_right (T₁ a - a r) (b r)]
    · rw [if_neg hj, if_neg hj]
      left
      have := hjob j (hcov j)
      linarith
  · intro j
    simp only [S]
    by_cases hj : j = r
    · rw [if_pos hj, if_pos hj]
      rw [hj]
      constructor
      · rcases le_total (T₁ a - a r) (b r) with h | h
        · rw [max_eq_right h]
          have := le_trans (le_max_right (T₂ b) (a r + b r)) (le_max_right (T₁ a) _)
          linarith
        · rw [max_eq_left h]
          linarith [le_max_left (T₁ a) (max (T₂ b) (a r + b r))]
      · have := le_trans (le_max_left (T₂ b) (a r + b r)) (le_max_right (T₁ a) _)
        linarith
    · rw [if_neg hj, if_neg hj]
      constructor
      · have := hend j hj
        linarith [ha r, le_max_left (T₁ a) (max (T₂ b) (a r + b r))]
      · have h1 := hendb j hj
        have hb1 : E + (T₂ b - b r) ≤ max (T₁ a) (max (T₂ b) (a r + b r)) := by
          rcases le_total D (b r) with h | h
          · rw [hE, max_eq_right h]
            have := le_trans (le_max_left (T₂ b) (a r + b r)) (le_max_right (T₁ a) _)
            linarith
          · rw [hE, max_eq_left h, hD]
            have := le_max_left (T₁ a) (max (T₂ b) (a r + b r))
            linarith
        linarith

end SchedSurvey.O2

namespace SchedSurvey.O2

lemma build_lists {n : ℕ} (a b : Fin n → ℝ) (r l : Fin n) (hrl : r ≠ l)
    (hr : ∀ j ∈ setA a b, b j ≤ a j → b j ≤ a r) (hl : ∀ j ∈ setB a b, a j ≤ b l) :
    ∃ LA LB : List (Fin n), LA.Nodup ∧ LB.Nodup ∧
      (∀ j, j ∈ LA ↔ (b j ≤ a j ∧ j ≠ r ∧ j ≠ l)) ∧
      (∀ j, j ∈ LB ↔ (a j < b j ∧ j ≠ r ∧ j ≠ l)) ∧
      (∀ x ∈ LB, a x ≤ b x ∧ a x ≤ b l) ∧ (∀ x ∈ LA, b x ≤ a x ∧ b x ≤ a r) := by
  classical
  refine ⟨(Finset.univ.filter (fun j => b j ≤ a j ∧ j ≠ r ∧ j ≠ l)).toList,
    (Finset.univ.filter (fun j => a j < b j ∧ j ≠ r ∧ j ≠ l)).toList,
    Finset.nodup_toList _, Finset.nodup_toList _, ?_, ?_, ?_, ?_⟩
  · intro j; simp
  · intro j; simp
  · intro x hx
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨hx.1.le, hl x ?_⟩
    simp [setB, hx.1]
  · intro x hx
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨hx.1, hr x ?_ hx.1⟩
    simp [setA, hx.1]

lemma main_schedule {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (r l : Fin n) (hrl : r ≠ l)
    (hr : ∀ j ∈ setA a b, b j ≤ a r) (hl : ∀ j ∈ setB a b, a j ≤ b l)
    (h52 : T₂ b - b r ≤ T₁ a - a l) :
    ∃ S : Schedule n, IsFeasible a b S ∧
      CompletesBy a b S (max (T₁ a) (max (T₂ b) (a r + b r))) := by
  obtain ⟨LA, LB, hLA, hLB, hLAm, hLBm, hB, hA⟩ :=
    build_lists a b r l hrl (fun j hj _ => hr j hj) hl
  obtain ⟨hnd, hcov⟩ := list_cover a b r l hrl LA LB hLA hLB hLAm hLBm
  exact master a b ha hb r l LA LB hB hA hnd hcov h52

end SchedSurvey.O2

open SchedSurvey.O2

theorem solution {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (r l : Fin n) (hrl : r ≠ l)
    (hr : ∀ j ∈ setA a b, b j ≤ a r) (hl : ∀ j ∈ setB a b, a j ≤ b l)
    (h52 : T₂ b - b r ≤ T₁ a - a l) (h2 : T₂ b - b r < a r) :
    ∃ S : Schedule n, IsFeasible a b S ∧ CompletesBy a b S (max (T₁ a) (a r + b r)) := by
  obtain ⟨S, hS, hC⟩ := main_schedule a b ha hb r l hrl hr hl h52
  refine ⟨S, hS, fun j => ?_⟩
  have hbd : max (T₁ a) (max (T₂ b) (a r + b r)) = max (T₁ a) (a r + b r) := by
    rw [max_eq_right (show T₂ b ≤ a r + b r by linarith)]
  rw [← hbd]; exact hC j

