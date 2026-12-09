-- Prove2me | solution 1 for SchedSurvey.O2.fig_5_2_combined_feasible
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:37:19.496824+00:00
-- url     : https://prove2.me/submissions/e3e45f66-00b3-4e9b-9dab-18ba0024c3ac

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


lemma list_cover {n : ℕ} (a b : Fin n → ℝ) (r l : Fin n) (hrl : r ≠ l)
    (LA LB : List (Fin n)) (hLA : LA.Nodup) (hLB : LB.Nodup)
    (hLAmem : ∀ j, j ∈ LA ↔ (b j ≤ a j ∧ j ≠ r ∧ j ≠ l))
    (hLBmem : ∀ j, j ∈ LB ↔ (a j < b j ∧ j ≠ r ∧ j ≠ l)) :
    (l :: LB ++ (LA ++ [r])).Nodup ∧ ∀ j, j ∈ l :: LB ++ (LA ++ [r]) := by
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
          linarith [h1.1, h2.1]
        · simp at h'; exact h1.2.1 h'
  · intro j
    by_cases hj1 : j = l
    · subst hj1; simp
    · by_cases hj2 : j = r
      · subst hj2; simp
      · rcases lt_or_ge (a j) (b j) with h | h
        · have := (hLBmem j).mpr ⟨h, hj2, hj1⟩
          simp [this]
        · have := (hLAmem j).mpr ⟨h, hj2, hj1⟩
          simp [this]

lemma sum_cover {n : ℕ} (p : Fin n → ℝ) (L : List (Fin n)) (hL : L.Nodup) (hcov : ∀ j, j ∈ L) :
    (L.map p).sum = ∑ j, p j := by
  rw [← List.sum_toFinset p hL]
  congr 1
  ext j; simp [hcov j]

end SchedSurvey.O2

open SchedSurvey.O2

theorem solution {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (r l : Fin n) (hrl : r ≠ l)
    (hr : ∀ j ∈ setA a b, b j ≤ a r) (hl : ∀ j ∈ setB a b, a j ≤ b l)
    (LA LB : List (Fin n)) (hLA : LA.Nodup) (hLB : LB.Nodup)
    (hLAmem : ∀ j, j ∈ LA ↔ (j ∈ setA a b ∧ j ≠ r ∧ j ≠ l))
    (hLBmem : ∀ j, j ∈ LB ↔ (j ∈ setB a b ∧ j ≠ r ∧ j ≠ l))
    (h52 : T₂ b - b r ≤ T₁ a - a l) :
    IsFeasible a b
        ⟨contigStart a (l :: LB ++ LA ++ [r]),
          fun j => T₁ a + b r - T₂ b + contigStart b (l :: LB ++ LA ++ [r]) j⟩ ∧
      CompletesBy a b
        ⟨contigStart a (l :: LB ++ LA ++ [r]),
          fun j => T₁ a + b r - T₂ b + contigStart b (l :: LB ++ LA ++ [r]) j⟩
        (T₁ a + b r) := by
  have hLAmem' : ∀ j, j ∈ LA ↔ (b j ≤ a j ∧ j ≠ r ∧ j ≠ l) := by
    intro j; rw [hLAmem]; simp [setA]
  have hLBmem' : ∀ j, j ∈ LB ↔ (a j < b j ∧ j ≠ r ∧ j ≠ l) := by
    intro j; rw [hLBmem]; simp [setB]
  have hB : ∀ x ∈ LB, a x ≤ b x ∧ a x ≤ b l := by
    intro x hx
    obtain ⟨h1, -, -⟩ := (hLBmem x).mp hx
    refine ⟨?_, hl x h1⟩
    exact ((hLBmem' x).mp hx).1.le
  have hA : ∀ x ∈ LA, b x ≤ a x ∧ b x ≤ a r := by
    intro x hx
    obtain ⟨h1, -, -⟩ := (hLAmem x).mp hx
    exact ⟨((hLAmem' x).mp hx).1, hr x h1⟩
  obtain ⟨hnd, hcov⟩ := list_cover a b r l hrl LA LB hLA hLB hLAmem' hLBmem'
  have hassoc : l :: LB ++ LA ++ [r] = l :: LB ++ (LA ++ [r]) := by simp
  rw [hassoc]
  set L := l :: LB ++ (LA ++ [r]) with hLdef
  have hT1 : (L.map a).sum = T₁ a := sum_cover a L hnd hcov
  have hT2 : (L.map b).sum = T₂ b := sum_cover b L hnd hcov
  have hDl : a l ≤ T₁ a + b r - T₂ b := by linarith
  have hjob : ∀ j ∈ L, contigStart a L j + a j ≤ (T₁ a + b r - T₂ b) + contigStart b L j :=
    fun j hj => combined a b r l LA LB hB hA _ (by rw [hT1, hT2]) hDl j hj
  have huniv : (Finset.univ : Finset (Fin n)) = L.toFinset := by
    ext j; simp [hcov j]
  constructor
  · unfold IsFeasible
    rw [huniv]
    exact feasible_block a b ha hb L hnd _ (by linarith [ha l]) hjob
  · intro j
    have h1 := cs_le_sum a ha L j (hcov j)
    have h2 := cs_le_sum b hb L j (hcov j)
    rw [hT1] at h1; rw [hT2] at h2
    constructor
    · show contigStart a L j + a j ≤ T₁ a + b r
      linarith [hb r]
    · show T₁ a + b r - T₂ b + contigStart b L j + b j ≤ T₁ a + b r
      linarith

