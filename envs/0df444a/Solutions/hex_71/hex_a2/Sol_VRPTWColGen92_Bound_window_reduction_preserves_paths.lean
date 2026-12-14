-- Prove2me | solution 1 for VRPTWColGen92.Bound.window_reduction_preserves_paths
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:42:00.905252+00:00
-- url     : https://prove2.me/submissions/7f073435-c4b3-4c6c-964a-2b03aaae003a

import Mathlib
import Definitions.hex_42.hex_fb.Def_VRPTWColGen92_Bound_Network
import Definitions.hex_98.hex_23.Def_VRPTWColGen92_Bound_WindowReduction
set_option autoImplicit false
namespace VRPTWColGen92.Bound

variable {n : ℕ}

/-- Schedule predicate on an arbitrary node list, using `getD` for indexing. -/
def Good (I : Instance n) (L : List (Fin (n + 1))) (T : ℕ → ℝ) : Prop :=
  T 0 = 0 ∧
    (∀ m, m + 1 < L.length → T m + I.t (L.getD m 0) (L.getD (m + 1) 0) ≤ T (m + 1)) ∧
    (∀ m, m < L.length → I.a (L.getD m 0) ≤ T m ∧ T m ≤ I.b (L.getD m 0))

theorem sched_iff (I : Instance n) (p : List (Fin (n + 1))) :
    Schedulable I p ↔ ∃ T, Good I (nodes p) T := by
  constructor
  · rintro ⟨T, h0, h1, h2⟩
    refine ⟨T, h0, fun m hm => ?_, fun m hm => ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hm]
      exact h1 m hm
    · rw [List.getD_eq_getElem _ _ hm]
      exact h2 m hm
  · rintro ⟨T, h0, h1, h2⟩
    refine ⟨T, h0, fun m hm => ?_, fun m hm => ?_⟩
    · have := h1 m hm
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hm] at this
    · have := h2 m hm
      rwa [List.getD_eq_getElem _ _ hm] at this

theorem reduce_arc (I : Instance n) (ρ : Rule) (k : Fin (n + 1)) :
    (reduce I ρ k).arc = I.arc := by cases ρ <;> rfl
theorem reduce_t (I : Instance n) (ρ : Rule) (k : Fin (n + 1)) :
    (reduce I ρ k).t = I.t := by cases ρ <;> rfl
theorem reduce_q (I : Instance n) (ρ : Rule) (k : Fin (n + 1)) :
    (reduce I ρ k).q = I.q := by cases ρ <;> rfl
theorem reduce_Q (I : Instance n) (ρ : Rule) (k : Fin (n + 1)) :
    (reduce I ρ k).Q = I.Q := by cases ρ <;> rfl

theorem reduce_mono (I : Instance n) (ρ : Rule) (k i : Fin (n + 1)) :
    I.a i ≤ (reduce I ρ k).a i ∧ (reduce I ρ k).b i ≤ I.b i := by
  cases ρ
  · simp only [reduce, Function.update_apply]
    split_ifs with h
    · subst h; exact ⟨le_max_left _ _, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
  · simp only [reduce, Function.update_apply]
    split_ifs with h
    · subst h; exact ⟨le_max_left _ _, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
  · simp only [reduce, Function.update_apply]
    split_ifs with h
    · subst h; exact ⟨le_rfl, min_le_left _ _⟩
    · exact ⟨le_rfl, le_rfl⟩
  · simp only [reduce, Function.update_apply]
    split_ifs with h
    · subst h; exact ⟨le_rfl, min_le_left _ _⟩
    · exact ⟨le_rfl, le_rfl⟩

theorem good_back (I : Instance n) (ρ : Rule) (k : Fin (n + 1)) (L : List (Fin (n + 1)))
    (T : ℕ → ℝ) (h : Good (reduce I ρ k) L T) : Good I L T := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, ?_, fun m hm => ?_⟩
  · intro m hm
    have := h1 m hm
    rwa [reduce_t] at this
  · obtain ⟨x, y⟩ := h2 m hm
    exact ⟨(reduce_mono I ρ k _).1.trans x, y.trans (reduce_mono I ρ k _).2⟩

/-- Rule 1 -/
theorem good_fwd1 (I : Instance n) (k : Fin (n + 1)) (L : List (Fin (n + 1)))
    (hk0 : ∀ m, L.getD m 0 = k → 0 < m ∧ m + 1 < L.length)
    (harc : ∀ m, m + 1 < L.length → I.arc (L.getD m 0) (L.getD (m + 1) 0))
    (T : ℕ → ℝ) (h : Good I L T) : Good (reduce I .minArrivalFromPred k) L T := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, fun m hm => ?_⟩
  obtain ⟨x, y⟩ := h2 m hm
  simp only [reduce, Function.update_apply]
  refine ⟨?_, y⟩
  split_ifs with hg
  · rw [hg] at x
    refine max_le x ?_
    obtain ⟨hpos, hlt⟩ := hk0 m hg
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hlt' : m' + 1 < L.length := by omega
    have ha := harc m' hlt'
    have hh1 := h1 m' hlt'
    have hh2 := (h2 m' (by omega)).1
    rw [hg] at ha hh1
    unfold predEarliest
    rw [Finset.fold_min_le]
    right
    refine ⟨L.getD m' 0, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    · linarith
  · exact x

/-- Rule 4 -/
theorem good_fwd4 (I : Instance n) (k : Fin (n + 1)) (L : List (Fin (n + 1)))
    (hk0 : ∀ m, L.getD m 0 = k → 0 < m ∧ m + 1 < L.length)
    (harc : ∀ m, m + 1 < L.length → I.arc (L.getD m 0) (L.getD (m + 1) 0))
    (T : ℕ → ℝ) (h : Good I L T) : Good (reduce I .maxDepartureToSucc k) L T := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, fun m hm => ?_⟩
  obtain ⟨x, y⟩ := h2 m hm
  simp only [reduce, Function.update_apply]
  refine ⟨x, ?_⟩
  split_ifs with hg
  · rw [hg] at y
    refine le_min y ?_
    obtain ⟨hpos, hlt⟩ := hk0 m hg
    have ha := harc m hlt
    have hh1 := h1 m hlt
    have hh2 := (h2 (m + 1) hlt).2
    rw [hg] at ha hh1
    unfold succLatest
    rw [Finset.le_fold_max]
    right
    refine ⟨L.getD (m + 1) 0, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    · linarith
  · exact y

/-- Rule 3 -/
theorem good_fwd3 (I : Instance n) (k : Fin (n + 1)) (L : List (Fin (n + 1)))
    (hk0 : ∀ m, L.getD m 0 = k → 0 < m ∧ m + 1 < L.length)
    (harc : ∀ m, m + 1 < L.length → I.arc (L.getD m 0) (L.getD (m + 1) 0))
    (T : ℕ → ℝ) (h : Good I L T) :
    ∃ T', Good (reduce I .maxDepartureFromPred k) L T' := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨T', hdef⟩ : ∃ T' : ℕ → ℝ, ∀ m, T' m =
      (if L.getD m 0 = k then
        min (T m) (max (I.a k) (T (m - 1) + I.t (L.getD (m - 1) 0) (L.getD m 0)))
      else T m) := ⟨_, fun m => rfl⟩
  have hle : ∀ m, T' m ≤ T m := by
    intro m
    rw [hdef]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨T', ?_, ?_, fun m hm => ?_⟩
  · have : ¬ L.getD 0 0 = k := fun hh => by have := (hk0 0 hh).1; omega
    rw [hdef, if_neg this]
    exact h0
  · intro m hm
    have hh := h1 m hm
    have hm' := hle m
    by_cases hg : L.getD (m + 1) 0 = k
    · have e1 : T' (m + 1) = min (T (m + 1))
          (max (I.a k) (T m + I.t (L.getD m 0) (L.getD (m + 1) 0))) := by
        rw [hdef, if_pos hg]
        simp only [Nat.add_sub_cancel]
      show T' m + I.t (L.getD m 0) (L.getD (m + 1) 0) ≤ T' (m + 1)
      rw [e1]
      refine le_min (by linarith) (le_trans ?_ (le_max_right _ _))
      linarith
    · show T' m + I.t (L.getD m 0) (L.getD (m + 1) 0) ≤ T' (m + 1)
      rw [hdef (m + 1), if_neg hg]
      linarith
  · obtain ⟨x, y⟩ := h2 m hm
    simp only [reduce, Function.update_apply]
    refine ⟨?_, ?_⟩
    · rw [hdef]
      split_ifs with hg
      · rw [hg] at x ⊢
        exact le_min x (le_max_left _ _)
      · exact x
    · split_ifs with hg
      · have y' := y
        rw [hg] at y'
        refine le_min ((hle m).trans y') ?_
        obtain ⟨hpos, hlt⟩ := hk0 m hg
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hlt' : m' + 1 < L.length := by omega
        have ha := harc m' hlt'
        have hh1 := h1 m' hlt'
        have hh2 := (h2 m' (by omega)).2
        have hT' : T' (m' + 1) ≤ max (I.a k) (T m' + I.t (L.getD m' 0) (L.getD (m' + 1) 0)) := by
          rw [hdef, if_pos hg]
          simp only [Nat.add_sub_cancel]
          exact min_le_right _ _
        refine hT'.trans ?_
        rw [hg] at ha ⊢
        unfold predLatest
        refine max_le ?_ ?_
        · rw [Finset.le_fold_max]; exact Or.inl le_rfl
        · rw [Finset.le_fold_max]
          right
          refine ⟨L.getD m' 0, ?_, ?_⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
          · rw [hg] at hh1
            linarith
      · exact (hle m).trans y

/-- Rule 2 -/
theorem good_fwd2 (I : Instance n) (k : Fin (n + 1)) (L : List (Fin (n + 1)))
    (hk0 : ∀ m, L.getD m 0 = k → 0 < m ∧ m + 1 < L.length)
    (harc : ∀ m, m + 1 < L.length → I.arc (L.getD m 0) (L.getD (m + 1) 0))
    (T : ℕ → ℝ) (h : Good I L T) :
    ∃ T', Good (reduce I .minArrivalToSucc k) L T' := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨T', hdef⟩ : ∃ T' : ℕ → ℝ, ∀ m, T' m =
      (if L.getD m 0 = k then
        max (T m) (min (I.b k) (T (m + 1) - I.t (L.getD m 0) (L.getD (m + 1) 0)))
      else T m) := ⟨_, fun m => rfl⟩
  have hge : ∀ m, T m ≤ T' m := by
    intro m
    rw [hdef]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hup : ∀ m, m + 1 < L.length →
      T' m + I.t (L.getD m 0) (L.getD (m + 1) 0) ≤ T (m + 1) := by
    intro m hm
    have hh := h1 m hm
    rw [hdef]
    split_ifs
    · have hm1 : max (T m) (min (I.b k) (T (m + 1) - I.t (L.getD m 0) (L.getD (m + 1) 0)))
          ≤ T (m + 1) - I.t (L.getD m 0) (L.getD (m + 1) 0) :=
        max_le (by linarith) (min_le_right _ _)
      linarith
    · linarith
  refine ⟨T', ?_, ?_, fun m hm => ?_⟩
  · have : ¬ L.getD 0 0 = k := fun hh => by have := (hk0 0 hh).1; omega
    rw [hdef, if_neg this]
    exact h0
  · intro m hm
    exact (hup m hm).trans (hge _)
  · obtain ⟨x, y⟩ := h2 m hm
    simp only [reduce, Function.update_apply]
    refine ⟨?_, ?_⟩
    · split_ifs with hg
      · rw [hg] at x
        refine max_le (x.trans (hge m)) ?_
        obtain ⟨hpos, hlt⟩ := hk0 m hg
        have ha := harc m hlt
        have hh2 := (h2 (m + 1) hlt).1
        rw [hg] at ha
        have hT : min (I.b k) (T (m + 1) - I.t (L.getD m 0) (L.getD (m + 1) 0)) ≤ T' m := by
          rw [hdef, if_pos hg]
          exact le_max_right _ _
        refine le_trans ?_ hT
        refine le_min ?_ ?_
        · unfold succEarliest
          rw [Finset.fold_min_le]
          left; exact le_rfl
        · unfold succEarliest
          rw [Finset.fold_min_le]
          right
          refine ⟨L.getD (m + 1) 0, ?_, ?_⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
          · rw [hg]
            linarith
      · exact x.trans (hge m)
    · by_cases hg : L.getD m 0 = k
      · rw [hdef, if_pos hg]
        refine max_le y ?_
        rw [hg]
        exact min_le_left _ _
      · rw [hdef, if_neg hg]; exact y

theorem nodes_facts (p : List (Fin (n + 1))) (hp : (0 : Fin (n + 1)) ∉ p) (k : Fin (n + 1))
    (hk : k ≠ 0) : ∀ m, (nodes p).getD m 0 = k → 0 < m ∧ m + 1 < (nodes p).length := by
  intro m hm
  have hlen : (nodes p).length = p.length + 2 := by simp [nodes]
  have hz : (nodes p).getD 0 0 = 0 := by simp [nodes]
  have hbig : ∀ m, p.length < m → (nodes p).getD m 0 = 0 := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [nodes, List.cons_append, List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    rcases Nat.eq_zero_or_pos (m' - p.length) with h | h
    · rw [h]; rfl
    · exact List.getD_eq_default _ _ (by simp; omega)
  constructor
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [hz] at hm; exact absurd hm.symm hk
    · exact h
  · by_contra hc
    have := hbig m (by omega)
    rw [this] at hm
    exact hk hm.symm

theorem nodes_arc (I : Instance n) (p : List (Fin (n + 1))) (h : ArcsOK I p) :
    ∀ m, m + 1 < (nodes p).length → I.arc ((nodes p).getD m 0) ((nodes p).getD (m + 1) 0) := by
  intro m hm
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hm]
  exact h m hm

theorem step_iff (I : Instance n) (ρ : Rule) (k : Fin (n + 1)) (hk : k ≠ 0)
    (p : List (Fin (n + 1))) : IsPath I p ↔ IsPath (reduce I ρ k) p := by
  have key : IsPath I p → Schedulable I p → Schedulable (reduce I ρ k) p := by
    intro hP hS
    obtain ⟨_, hp0, hA, _, _⟩ := hP
    obtain ⟨T, hT⟩ := (sched_iff I p).1 hS
    have hk0 := nodes_facts p hp0 k hk
    have harc := nodes_arc I p hA
    rw [sched_iff]
    cases ρ
    · exact ⟨T, good_fwd1 I k _ hk0 harc T hT⟩
    · exact good_fwd2 I k _ hk0 harc T hT
    · exact good_fwd3 I k _ hk0 harc T hT
    · exact ⟨T, good_fwd4 I k _ hk0 harc T hT⟩
  have back : Schedulable (reduce I ρ k) p → Schedulable I p := by
    intro hS
    obtain ⟨T, hT⟩ := (sched_iff _ p).1 hS
    exact (sched_iff I p).2 ⟨T, good_back I ρ k _ T hT⟩
  constructor
  · intro hP
    obtain ⟨a, b, c, d, e⟩ := hP
    refine ⟨a, b, ?_, key ⟨a, b, c, d, e⟩ d, ?_⟩
    · intro j hj
      have := c j hj
      rwa [← reduce_arc I ρ k] at this
    · have : load (reduce I ρ k) p = load I p := by simp only [load, reduce_q]
      rw [this, reduce_Q]; exact e
  · intro hP
    obtain ⟨a, b, c, d, e⟩ := hP
    have c' : ArcsOK I p := by
      intro j hj
      have := c j hj
      rwa [reduce_arc] at this
    have e' : load I p ≤ I.Q := by
      have : load (reduce I ρ k) p = load I p := by simp only [load, reduce_q]
      rw [this, reduce_Q] at e; exact e
    exact ⟨a, b, c', back d, e'⟩

theorem main {n : ℕ} (I : Instance n)
    (steps : List (Rule × Fin (n + 1))) (hsteps : ∀ s ∈ steps, s.2 ≠ 0)
    (p : List (Fin (n + 1))) :
    IsPath I p ↔ IsPath (reduceSeq I steps) p := by
  induction steps generalizing I with
  | nil => exact Iff.rfl
  | cons s rest ih =>
    have h1 := step_iff I s.1 s.2 (hsteps s (by simp)) p
    have h2 := ih (reduce I s.1 s.2) (fun x hx => hsteps x (by simp [hx]))
    exact h1.trans h2

end VRPTWColGen92.Bound

theorem solution {n : ℕ} (I : VRPTWColGen92.Bound.Instance n)
    (steps : List (VRPTWColGen92.Bound.Rule × Fin (n + 1))) (hsteps : ∀ s ∈ steps, s.2 ≠ 0)
    (p : List (Fin (n + 1))) :
    VRPTWColGen92.Bound.IsPath I p ↔
      VRPTWColGen92.Bound.IsPath (VRPTWColGen92.Bound.reduceSeq I steps) p :=
  VRPTWColGen92.Bound.main I steps hsteps p
