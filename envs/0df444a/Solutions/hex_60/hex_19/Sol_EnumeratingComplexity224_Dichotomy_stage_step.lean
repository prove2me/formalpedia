-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.stage_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:08.470782+00:00
-- url     : https://prove2.me/submissions/1105cf1a-3aec-4272-beb8-58b643bb4316

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

open EnumeratingComplexity224.Dichotomy

namespace EC224A

theorem mem_words (t : ℕ) (u : Word) : u ∈ words t ↔ u.length = t := by
  induction t generalizing u with
  | zero => simp [words]
  | succ t ih =>
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, h | h⟩ <;> subst h <;> simp [(ih v).1 hv]
    · intro h
      have hne : u ≠ [] := by rintro rfl; simp at h
      refine ⟨u.dropLast, (ih _).2 (by simp [h]), ?_⟩
      have := (List.dropLast_append_getLast hne).symm
      cases hb : u.getLast hne
      · left; rw [hb] at this; exact this
      · right; rw [hb] at this; exact this

theorem lookup_map (u : Word) (g : Word × SlowState → SlowState) :
    ∀ b : Table, lookup u (b.map (fun row => (row.1, g row))) =
      if u ∈ b.map Prod.fst then g (u, lookup u b) else lookup u b
  | [] => by simp [lookup]
  | (v, s) :: rest => by
    by_cases h : u = v
    · subst h; simp [lookup]
    · have := lookup_map u g rest
      simp only [List.map_cons, lookup, h, if_false, List.mem_cons, false_or]
      exact this

theorem lookup_mapWords (u : Word) (f : Word → SlowState) :
    ∀ L : List Word, lookup u (L.map (fun v => (v, f v))) =
      if u ∈ L then f u else ((∅ : Finset ℕ), false, false, false)
  | [] => by simp [lookup]
  | v :: rest => by
    by_cases h : u = v
    · subst h; simp [lookup]
    · have := lookup_mapWords u f rest
      simp only [List.map_cons, lookup, h, if_false, List.mem_cons, false_or]
      exact this

theorem keys_collectOnce (p : Machine) (k t : ℕ) (b : Table) :
    (collectOnce p k t b).map Prod.fst = b.map Prod.fst := by
  unfold collectOnce
  split <;> simp

theorem keys_collectLoop (p : Machine) (k t : ℕ) :
    ∀ (n : ℕ) (b : Table), (collectLoop p k t n b).map Prod.fst = b.map Prod.fst
  | 0, b => rfl
  | n + 1, b => by
    simp only [collectLoop]
    rw [keys_collectLoop p k t n, keys_collectOnce]

theorem keys_mapWords (f : Word → SlowState) :
    ∀ L : List Word, (L.map (fun v => (v, f v))).map Prod.fst = L
  | [] => rfl
  | v :: L => by simp only [List.map_cons]; rw [keys_mapWords f L]

theorem keys_scatter (m p : Machine) (l t : ℕ) (old : Table) :
    (scatterTable m p l t old).map Prod.fst = words t := by
  unfold scatterTable
  exact keys_mapWords _ _

theorem keys_history (m p : Machine) (k l : ℕ) :
    ∀ t, (history m p k l t).map Prod.fst = words t
  | 0 => rfl
  | t + 1 => by
    simp only [history]
    rw [keys_collectLoop, keys_scatter]


theorem lookup_collectOnce (p : Machine) (k t : ℕ) (b : Table) (u : Word) :
    lookup u (collectOnce p k t b) = lookup u b ∨
      ∃ F, eligible p t F (u, lookup u b) = true ∧
        lookup u (collectOnce p k t b) = (F, true, released (lookup u b), true) := by
  unfold collectOnce
  split
  · left; rfl
  · rename_i F _
    rw [lookup_map u (fun row => if eligible p t F row = true then
        (F, true, released row.2, true) else row.2) b]
    split_ifs with h1 h2
    · right; exact ⟨F, h2, rfl⟩
    · left; rfl
    · left; rfl

def Rel (p : Machine) (t : ℕ) (u : Word) (s0 s' : SlowState) : Prop :=
  s' = s0 ∨
    (collected s' = true ∧ frozen s' = true ∧ released s' = released s0 ∧
      frozen s0 = false ∧ position s0 ⊆ position s' ∧
      position s' ⊆ fastPosition p t u)

theorem rel_collectOnce (p : Machine) (k t : ℕ) (b : Table) (u : Word) (s0 : SlowState)
    (h : Rel p t u s0 (lookup u b)) : Rel p t u s0 (lookup u (collectOnce p k t b)) := by
  rcases lookup_collectOnce p k t b u with h1 | ⟨F, hel, h1⟩
  · rw [h1]; exact h
  · rw [h1]
    simp only [eligible, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at hel
    obtain ⟨hfr, hsub, hF⟩ := hel
    rcases h with h | ⟨_, hfr', _⟩
    · right
      rw [h] at hfr hsub ⊢
      exact ⟨rfl, rfl, rfl, hfr, hsub, hF⟩
    · rw [hfr'] at hfr; exact absurd hfr (by decide)

theorem rel_collectLoop (p : Machine) (k t : ℕ) (u : Word) (s0 : SlowState) :
    ∀ (n : ℕ) (b : Table), Rel p t u s0 (lookup u b) →
      Rel p t u s0 (lookup u (collectLoop p k t n b))
  | 0, b, h => h
  | n + 1, b, h => by
    simp only [collectLoop]
    exact rel_collectLoop p k t u s0 n _ (rel_collectOnce p k t b u s0 h)

theorem tapePrefix_length (w : Tape) (t : ℕ) : (tapePrefix w t).length = t := by
  simp [tapePrefix]

theorem tapePrefix_take (w : Tape) (t : ℕ) : (tapePrefix w (t + 1)).take t = tapePrefix w t := by
  simp [tapePrefix, List.range_succ]

theorem lookup_scatter (m p : Machine) (l t : ℕ) (old : Table) (u : Word)
    (hu : u.length = t) :
    lookup u (scatterTable m p l t old) =
      (let s := lookup (u.take (t - 1)) old
       let hit := frozen s && (catPositions m l t).contains (position s)
       if hit then (fastPosition p t u, false, true, false)
         else (position s, frozen s, false, false)) := by
  unfold scatterTable
  rw [lookup_mapWords]
  rw [if_pos ((mem_words t u).2 hu)]

theorem stage_step (m p : Machine) (k l : ℕ) (w : Tape) :
    slowState m p k l 0 w = ((∅ : Finset ℕ), false, false, false) ∧
    ∀ t : ℕ,
      let s := slowState m p k l t w
      let s' := slowState m p k l (t + 1) w
      let s0 : SlowState :=
        if (frozen s && (catPositions m l (t + 1)).contains (position s)) = true then
          (fastPosition p (t + 1) (tapePrefix w (t + 1)), false, true, false)
        else (position s, frozen s, false, false)
      s' = s0 ∨
        (collected s' = true ∧ frozen s' = true ∧ released s' = released s0 ∧
          frozen s0 = false ∧ position s0 ⊆ position s' ∧
          position s' ⊆ fastPosition p (t + 1) (tapePrefix w (t + 1))) := by
  refine ⟨?_, ?_⟩
  · simp [slowState, history, tapePrefix, lookup]
  · intro t
    intro s s' s0
    have hs' : s' = lookup (tapePrefix w (t + 1))
        (collectLoop p k (t + 1) (2 ^ (k + 2))
          (scatterTable m p l (t + 1) (history m p k l t))) := rfl
    have hsc : lookup (tapePrefix w (t + 1)) (scatterTable m p l (t + 1) (history m p k l t))
        = s0 := by
      rw [lookup_scatter m p l (t + 1) _ _ (tapePrefix_length w _)]
      simp only [Nat.add_sub_cancel, tapePrefix_take]
      rfl
    have := rel_collectLoop p k (t + 1) (tapePrefix w (t + 1)) s0 (2 ^ (k + 2))
      (scatterTable m p l (t + 1) (history m p k l t)) (by rw [hsc]; left; rfl)
    rw [← hs'] at this
    exact this

theorem frozen_succ (m p : Machine) (k l : ℕ) (w : Tape) (t : ℕ)
    (hr : released (slowState m p k l (t + 1) w) = false)
    (hf : frozen (slowState m p k l t w) = true) :
    frozen (slowState m p k l (t + 1) w) = true := by
  have h := (stage_step m p k l w).2 t
  simp only at h
  split_ifs at h with hit
  · rcases h with h | ⟨_, _, h2, _⟩
    · rw [h] at hr; simp [released] at hr
    · rw [h2] at hr; simp [released] at hr
  · rcases h with h | ⟨_, h1, _⟩
    · rw [h]; simpa [frozen] using hf
    · exact h1

theorem collected_frozen (m p : Machine) (k l : ℕ) (w : Tape) (t : ℕ)
    (hc : collected (slowState m p k l t w) = true) :
    frozen (slowState m p k l t w) = true := by
  cases t with
  | zero => rw [(stage_step m p k l w).1] at hc; simp [collected] at hc
  | succ t =>
    have h := (stage_step m p k l w).2 t
    simp only at h
    rcases h with h | ⟨_, h1, _⟩
    · rw [h] at hc; split_ifs at hc <;> simp [collected] at hc
    · exact h1

theorem case_trichotomy (m p : Machine) (k l : ℕ) (w : Tape) :
    caseA m p k l w ∨ caseB m p k l w ∨ caseC m p k l w := by
  by_cases hA : caseA m p k l w
  · exact Or.inl hA
  right
  unfold caseA at hA
  push Not at hA
  obtain ⟨T, hT⟩ := hA
  have hT' : ∀ t ≥ T, released (slowState m p k l t w) = false := by
    intro t ht
    have := hT t ht
    simpa using this
  by_cases hB : ∃ t1 ≥ T, frozen (slowState m p k l t1 w) = true
  · left
    obtain ⟨t1, ht1, hf1⟩ := hB
    refine ⟨t1, fun t ht => ⟨?_, hT' t (le_trans ht1 ht)⟩⟩
    induction t, ht using Nat.le_induction with
    | base => exact hf1
    | succ n hn ih => exact frozen_succ m p k l w n (hT' _ (by omega)) ih
  · right
    push Not at hB
    refine ⟨T, fun t ht => ⟨?_, hT' t ht, ?_⟩⟩
    · simpa using hB t ht
    · by_contra hc
      have := collected_frozen m p k l w t (by simpa using hc)
      have h2 := hB t ht
      simp_all

end EC224A

theorem solution (m p : Machine) (k l : ℕ) (w : Tape) :
    slowState m p k l 0 w = ((∅ : Finset ℕ), false, false, false) ∧
    ∀ t : ℕ,
      let s := slowState m p k l t w
      let s' := slowState m p k l (t + 1) w
      let s0 : SlowState :=
        if (frozen s && (catPositions m l (t + 1)).contains (position s)) = true then
          (fastPosition p (t + 1) (tapePrefix w (t + 1)), false, true, false)
        else (position s, frozen s, false, false)
      s' = s0 ∨
        (collected s' = true ∧ frozen s' = true ∧ released s' = released s0 ∧
          frozen s0 = false ∧ position s0 ⊆ position s' ∧
          position s' ⊆ fastPosition p (t + 1) (tapePrefix w (t + 1))) := EC224A.stage_step m p k l w
