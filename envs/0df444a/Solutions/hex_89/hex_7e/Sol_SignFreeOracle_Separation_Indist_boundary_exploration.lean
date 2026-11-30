-- Prove2me | solution 1 for SignFreeOracle.Separation.Indist.boundary_exploration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:49.326665+00:00
-- url     : https://prove2.me/submissions/04e14bfb-1f81-41cf-bc5d-ea997ad7d41e

import Theorems.hex_74.hex_3b.Thm_SignFreeOracle_Separation_lemma_4_2
import Theorems.hex_38.hex_14.Thm_SignFreeOracle_Separation_lemma_2_8
import Theorems.hex_93.hex_0b.Thm_SignFreeOracle_Separation_Tree_hitting_general
import Theorems.hex_8b.hex_80.Thm_SignFreeOracle_Separation_Indist_attached_copies
import Theorems.hex_e5.hex_38.Thm_SignFreeOracle_Separation_Diag_yes_maxDegree
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments

set_option autoImplicit false

namespace SignFreeOracle.Separation.BNDSim

open DynOracleConn

variable {N M : ℕ}

abbrev GT := ProbeTree (Fin N × ℕ) (Fin N) Bool
abbrev TT := ProbeTree (Fin M × ℕ) (Fin M) Bool

theorem transcript_probe {Q Ans R : Type} (q : Q) (k : Ans → ProbeTree Q Ans R) (O : Q → Ans) :
    (ProbeTree.probe q k).transcript O = (q, O q) :: (k (O q)).transcript O := rfl

theorem cost_probe {Q Ans R : Type} (q : Q) (k : Ans → ProbeTree Q Ans R) (O : Q → Ans) :
    (ProbeTree.probe q k).cost O = (k (O q)).cost O + 1 := by
  simp [ProbeTree.cost, transcript_probe]

theorem cost_done {Q Ans R : Type} (r : R) (O : Q → Ans) :
    (ProbeTree.done r : ProbeTree Q Ans R).cost O = 0 := rfl

theorem mem_transcript_ans {Q Ans R : Type} (P : ProbeTree Q Ans R) (O : Q → Ans) :
    ∀ e ∈ P.transcript O, e.2 = O e.1 := by
  induction P with
  | done r => simp [ProbeTree.transcript]
  | probe q k ih =>
    intro e he
    rw [transcript_probe] at he
    rcases List.mem_cons.mp he with h | h
    · subst h; rfl
    · exact ih _ e h

def fetchT (t0 : Fin M) : ℕ → (List (Fin M) → @TT M) → @TT M
  | 0, cont => cont []
  | m + 1, cont => fetchT t0 m (fun l => .probe (t0, m) (fun a => cont (l ++ [a])))

def fl (t0 : Fin M) (O : Fin M × ℕ → Fin M) (m : ℕ) : List (Fin M) :=
  (List.range m).map fun j => O (t0, j)

theorem fetchT_transcript (t0 : Fin M) (O : Fin M × ℕ → Fin M) :
    ∀ (m : ℕ) (cont : List (Fin M) → @TT M),
      (fetchT t0 m cont).transcript O =
        ((List.range m).map fun j => ((t0, j), O (t0, j))) ++ (cont (fl t0 O m)).transcript O := by
  intro m
  induction m with
  | zero => intro cont; simp [fetchT, fl]
  | succ m ih =>
    intro cont
    simp only [fetchT]
    rw [ih, transcript_probe]
    simp [fl, List.range_succ]

theorem fetchT_cost (t0 : Fin M) (O : Fin M × ℕ → Fin M) (m : ℕ) (cont : List (Fin M) → @TT M) :
    (fetchT t0 m cont).cost O = (cont (fl t0 O m)).cost O + m := by
  simp [ProbeTree.cost, fetchT_transcript, Nat.add_comm]

section Sim

variable (φ : Fin M → Fin N) (inS : Fin N → Option (Fin M)) (t0 : Fin M) (D : ℕ) (gu : Fin N)
  (Oout : Fin N × ℕ → Fin N)

noncomputable def rootAns (s : Finset (Fin M)) (i : ℕ) : Fin N := by
  classical
  exact ((insert gu (s.image φ)).sort (· ≤ ·)).getD i (φ t0)

noncomputable def simT : List (Fin M) → Option (Finset (Fin M)) → @GT N → @TT M
  | _, _, .done b => .done b
  | seen, cache, .probe q k =>
    match inS q.1 with
    | none => simT seen cache (k (Oout q))
    | some t =>
      if t = t0 then
        match cache with
        | some s => simT seen cache (k (rootAns φ t0 gu s q.2))
        | none => fetchT t0 D (fun l =>
            simT (l ++ seen) (some l.toFinset) (k (rootAns φ t0 gu l.toFinset q.2)))
      else if t ∈ seen then .probe (t, q.2) (fun a => simT (a :: seen) cache (k (φ a)))
      else .done false

end Sim

section SimLemmas

variable (φ : Fin M → Fin N) (inS : Fin N → Option (Fin M)) (t0 : Fin M) (D : ℕ) (gu : Fin N)
  (Oout : Fin N × ℕ → Fin N) (OT : Fin M × ℕ → Fin M)

noncomputable def Oprime : Fin N × ℕ → Fin N := fun q =>
  match inS q.1 with
  | none => Oout q
  | some t => if t = t0 then rootAns φ t0 gu (fl t0 OT D).toFinset q.2 else φ (OT (t, q.2))

theorem simT_probe (seen : List (Fin M)) (cache : Option (Finset (Fin M))) (q : Fin N × ℕ)
    (k : Fin N → @GT N) :
    simT φ inS t0 D gu Oout seen cache (.probe q k) =
      match inS q.1 with
      | none => simT φ inS t0 D gu Oout seen cache (k (Oout q))
      | some t =>
        if t = t0 then
          match cache with
          | some s => simT φ inS t0 D gu Oout seen cache (k (rootAns φ t0 gu s q.2))
          | none => fetchT t0 D (fun l =>
              simT φ inS t0 D gu Oout (l ++ seen) (some l.toFinset) (k (rootAns φ t0 gu l.toFinset q.2)))
        else if t ∈ seen then .probe (t, q.2) (fun a => simT φ inS t0 D gu Oout (a :: seen) cache (k (φ a)))
        else .done false := by
  rw [simT.eq_def]

theorem simT_cost : ∀ (P : @GT N) (seen : List (Fin M)) (cache : Option (Finset (Fin M))),
    (cache = none ∨ cache = some (fl t0 OT D).toFinset) →
    (simT φ inS t0 D gu Oout seen cache P).cost OT ≤
      P.cost (Oprime φ inS t0 D gu Oout OT) + (if cache = none then D else 0) := by
  intro P
  induction P with
  | done b => intro seen cache _; simp [simT, cost_done]
  | probe q k ih =>
    intro seen cache hc
    rw [simT_probe, cost_probe]
    rcases hq : inS q.1 with _ | t
    · simp only
      have : Oprime φ inS t0 D gu Oout OT q = Oout q := by simp [Oprime, hq]
      rw [this]
      have := ih (Oout q) seen cache hc
      omega
    · simp only
      by_cases ht : t = t0
      · subst ht
        have hO : Oprime φ inS t D gu Oout OT q = rootAns φ t gu (fl t OT D).toFinset q.2 := by
          simp [Oprime, hq]
        rw [hO]
        rcases hc with hc | hc
        · subst hc
          simp only [if_true]
          rw [fetchT_cost]
          have := ih (rootAns φ t gu (fl t OT D).toFinset q.2) (fl t OT D ++ seen)
            (some (fl t OT D).toFinset) (Or.inr rfl)
          simp only [reduceCtorEq, if_false] at this
          omega
        · subst hc
          simp only [if_true, reduceCtorEq, if_false]
          have := ih (rootAns φ t gu (fl t OT D).toFinset q.2) seen _ (Or.inr rfl)
          simp only [reduceCtorEq, if_false] at this
          omega
      · simp only [ht, if_false]
        by_cases hs : t ∈ seen
        · simp only [hs, if_true]
          rw [cost_probe]
          have hO : Oprime φ inS t0 D gu Oout OT q = φ (OT (t, q.2)) := by simp [Oprime, hq, ht]
          rw [hO]
          have := ih (φ (OT (t, q.2))) (OT (t, q.2) :: seen) cache hc
          omega
        · simp only [hs, if_false, cost_done]
          omega

end SimLemmas

section Good

def GoodL (t0 : Fin M) : List ((Fin M × ℕ) × Fin M) → List ((Fin M × ℕ) × Fin M) → Prop
  | _, [] => True
  | pre, e :: l => (e.1.1 = t0 ∨ ∃ old ∈ pre, e.1.1 = old.2) ∧ GoodL t0 (pre ++ [e]) l

theorem GoodL_append (t0 : Fin M) : ∀ (l1 l2 pre : List ((Fin M × ℕ) × Fin M)),
    GoodL t0 pre l1 → GoodL t0 (pre ++ l1) l2 → GoodL t0 pre (l1 ++ l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 pre _ h; simpa using h
  | cons e l ih =>
    intro l2 pre h1 h2
    refine ⟨h1.1, ih l2 (pre ++ [e]) h1.2 ?_⟩
    simpa using h2

theorem GoodL_root (t0 : Fin M) : ∀ (l pre : List ((Fin M × ℕ) × Fin M)),
    (∀ e ∈ l, e.1.1 = t0) → GoodL t0 pre l := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons e l ih =>
    intro pre h
    exact ⟨Or.inl (h e (by simp)), ih _ (fun e' he' => h e' (by simp [he']))⟩

theorem GoodL_index (t0 : Fin M) : ∀ (l pre : List ((Fin M × ℕ) × Fin M)), GoodL t0 pre l →
    ∀ k e, l[k]? = some e → e.1.1 = t0 ∨ ∃ old ∈ pre ++ l.take k, e.1.1 = old.2 := by
  intro l
  induction l with
  | nil => intro _ _ k e h; simp at h
  | cons x l ih =>
    intro pre h k e he
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      rcases h.1 with h1 | ⟨old, ho, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨old, by simp [ho], h2⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at he
      rcases ih (pre ++ [x]) h.2 k e he with h1 | ⟨old, ho, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨old, by simpa using ho, h2⟩

variable (φ : Fin M → Fin N) (inS : Fin N → Option (Fin M)) (t0 : Fin M) (D : ℕ) (gu : Fin N)
  (Oout : Fin N × ℕ → Fin N) (OT : Fin M × ℕ → Fin M)

theorem simT_good : ∀ (P : @GT N) (seen : List (Fin M)) (cache : Option (Finset (Fin M)))
    (pre : List ((Fin M × ℕ) × Fin M)), (∀ t ∈ seen, ∃ old ∈ pre, old.2 = t) →
    GoodL t0 pre ((simT φ inS t0 D gu Oout seen cache P).transcript OT) := by
  intro P
  induction P with
  | done b => intro _ _ _ _; simp [simT, ProbeTree.transcript, GoodL]
  | probe q k ih =>
    intro seen cache pre hs
    rw [simT_probe]
    rcases hq : inS q.1 with _ | t
    · exact ih _ seen cache pre hs
    · simp only
      by_cases ht : t = t0
      · subst ht
        simp only [if_true]
        rcases cache with _ | s
        · simp only
          rw [fetchT_transcript]
          refine GoodL_append t _ _ pre (GoodL_root t _ _ (by simp)) (ih _ _ _ _ ?_)
          intro t' ht'
          rcases List.mem_append.mp ht' with h | h
          · simp only [fl, List.mem_map, List.mem_range] at h
            obtain ⟨j, hj, rfl⟩ := h
            exact ⟨((t, j), OT (t, j)), by simp [hj], rfl⟩
          · obtain ⟨old, ho, h2⟩ := hs t' h
            exact ⟨old, by simp [ho], h2⟩
        · exact ih _ seen _ pre hs
      · simp only [ht, if_false]
        by_cases hst : t ∈ seen
        · simp only [hst, if_true, transcript_probe]
          refine ⟨Or.inr ?_, ih _ _ _ _ ?_⟩
          · obtain ⟨old, ho, h2⟩ := hs t hst
            exact ⟨old, ho, h2.symm⟩
          · intro t' ht'
            rcases List.mem_cons.mp ht' with h | h
            · exact ⟨((t, q.2), OT (t, q.2)), by simp, h.symm⟩
            · obtain ⟨old, ho, h2⟩ := hs t' h
              exact ⟨old, by simp [ho], h2⟩
        · simp [hst, ProbeTree.transcript, GoodL]

end Good

section Faith

variable (φ : Fin M → Fin N) (inS : Fin N → Option (Fin M)) (t0 : Fin M) (D : ℕ) (gu : Fin N)
  (Oout : Fin N × ℕ → Fin N) (OT : Fin M × ℕ → Fin M)

theorem rootAns_cases (s : Finset (Fin M)) (i : ℕ) :
    rootAns φ t0 gu s i = φ t0 ∨ rootAns φ t0 gu s i = gu ∨ ∃ t ∈ s, rootAns φ t0 gu s i = φ t := by
  classical
  unfold rootAns
  rw [List.getD_eq_getElem?_getD]
  rcases h : ((insert gu (s.image φ)).sort (· ≤ ·))[i]? with _ | x
  · left; simp
  · right
    have hx : x ∈ (insert gu (s.image φ)).sort (· ≤ ·) := List.mem_of_getElem? h
    rw [Finset.mem_sort, Finset.mem_insert, Finset.mem_image] at hx
    simp only [Option.getD_some]
    rcases hx with hx | ⟨t, ht, rfl⟩
    · left; exact hx
    · right; exact ⟨t, ht, rfl⟩

def Cond (Mk : Fin M → Prop) (H : List ((Fin N × ℕ) × Fin N)) (seen : List (Fin M)) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∀ e, H[j]? = some e →
    (inS e.1.1 = none → Oprime φ inS t0 D gu Oout OT e.1 = e.2 ∧ ∀ t, e.2 = φ t → t = t0) ∧
    (inS e.1.1 = some t0 → Oprime φ inS t0 D gu Oout OT e.1 = e.2) ∧
    (∀ t, inS e.1.1 = some t → t ≠ t0 →
      (t ∈ seen ∨ ∃ j' < j, ∃ e', H[j']? = some e' ∧ inS e'.1.1 ≠ none ∧ e'.2 = φ t) ∧
      (¬ Mk t → Oprime φ inS t0 D gu Oout OT e.1 = e.2))

theorem cond_tail (Mk : Fin M → Prop) (e0 : (Fin N × ℕ) × Fin N) (H : List ((Fin N × ℕ) × Fin N))
    (seen seen' : List (Fin M)) (k : ℕ)
    (h : Cond φ inS t0 D gu Oout OT Mk (e0 :: H) seen (k + 1))
    (h0 : ∀ t, inS e0.1.1 ≠ none → e0.2 = φ t → t ≠ t0 → t ∈ seen')
    (hss : ∀ t ∈ seen, t ∈ seen') :
    Cond φ inS t0 D gu Oout OT Mk H seen' k := by
  intro j hj e he
  obtain ⟨h1, h2, h3⟩ := h (j + 1) (by omega) e (by simpa using he)
  refine ⟨h1, h2, fun t ht htt => ⟨?_, (h3 t ht htt).2⟩⟩
  rcases (h3 t ht htt).1 with hs | ⟨j', hj', e', he', hne, heq⟩
  · exact Or.inl (hss t hs)
  · cases j' with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he'
      subst he'
      exact Or.inl (h0 t hne heq htt)
    | succ j'' =>
      exact Or.inr ⟨j'', by omega, e', by simpa using he', hne, heq⟩

theorem simT_faith (hφ : Function.Injective φ) (hgu : ∀ t, φ t ≠ gu) (Mk : Fin M → Prop)
    (hMk0 : ¬ Mk t0) (OG : Fin N × ℕ → Fin N) :
    ∀ (P : @GT N) (seen : List (Fin M)) (cache : Option (Finset (Fin M))),
    (cache = none ∨ cache = some (fl t0 OT D).toFinset) →
    (cache = some (fl t0 OT D).toFinset → ∀ t ∈ (fl t0 OT D).toFinset, t ∈ seen) →
    ∀ k, (∃ e, (P.transcript OG)[k]? = some e ∧ inS e.1.1 ≠ none ∧ ∃ m, Mk m ∧ e.2 = φ m) →
    Cond φ inS t0 D gu Oout OT Mk (P.transcript OG) seen k →
    (∃ t ∈ seen, Mk t) ∨ ∃ e ∈ (simT φ inS t0 D gu Oout seen cache P).transcript OT, Mk e.2 := by
  intro P
  induction P with
  | done b => intro _ _ _ _ k hk _; simp [ProbeTree.transcript] at hk
  | probe q k ih =>
    intro seen cache hc hsF idx hk hC
    rw [transcript_probe] at hk hC
    have hC0 := hC 0 (Nat.zero_le _) (q, OG q) (by simp)
    simp only at hC0
    rw [simT_probe]
    rcases hq : inS q.1 with _ | t
    ·
      simp only
      have hO : Oout q = OG q := by
        have := (hC0.1 hq).1; simpa [Oprime, hq] using this
      cases idx with
      | zero =>
        obtain ⟨e, he, hne, -⟩ := hk
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        subst he; exact absurd hq hne
      | succ idx =>
        rw [hO]
        refine ih (OG q) seen cache hc hsF idx ?_ ?_
        · obtain ⟨e, he, h2⟩ := hk; exact ⟨e, by simpa using he, h2⟩
        · exact cond_tail φ inS t0 D gu Oout OT Mk _ _ seen seen idx hC
            (fun t hne _ _ => absurd hq hne) (fun t ht => ht)
    · simp only
      by_cases ht : t = t0
      · subst ht
        simp only [if_true]
        have hO : rootAns φ t gu (fl t OT D).toFinset q.2 = OG q := by
          have := hC0.2.1 hq; simpa [Oprime, hq] using this
        have hmemF : ∀ m, OG q = φ m → m ≠ t → m ∈ (fl t OT D).toFinset := by
          intro m hm hmt
          rcases rootAns_cases φ t gu (fl t OT D).toFinset q.2 with h | h | ⟨t', ht', h⟩
          · rw [hO, hm] at h; exact absurd (hφ h) hmt
          · rw [hO, hm] at h; exact absurd h (hgu m)
          · rw [hO, hm] at h; rw [hφ h]; exact ht'
        rcases hc with hc | hc
        · subst hc
          simp only
          rw [fetchT_transcript]
          cases idx with
          | zero =>
            obtain ⟨e, he, -, m, hm, hem⟩ := hk
            simp only [List.getElem?_cons_zero, Option.some.injEq] at he
            subst he
            have hmF := hmemF m hem (fun h => hMk0 (h ▸ hm))
            simp only [List.mem_toFinset, fl, List.mem_map, List.mem_range] at hmF
            obtain ⟨j, hj, hjm⟩ := hmF
            right
            exact ⟨((t, j), OT (t, j)), List.mem_append_left _ (by simp [hj]), by simpa [hjm] using hm⟩
          | succ idx =>
            have := ih (rootAns φ t gu (fl t OT D).toFinset q.2) (fl t OT D ++ seen)
              (some (fl t OT D).toFinset) (Or.inr rfl)
              (fun _ t' ht' => List.mem_append_left _ (List.mem_toFinset.mp ht')) idx
              (by rw [hO]; obtain ⟨e, he, h2⟩ := hk; exact ⟨e, by simpa using he, h2⟩)
              (by
                rw [hO]
                exact cond_tail φ inS t D gu Oout OT Mk _ _ seen _ idx hC
                  (fun t' _ h2 h3 => List.mem_append_left _ (List.mem_toFinset.mp (hmemF t' h2 h3)))
                  (fun t' h => List.mem_append_right _ h))
            rcases this with ⟨t', ht', hm⟩ | ⟨e, he, hm⟩
            · rcases List.mem_append.mp ht' with h | h
              · right
                simp only [fl, List.mem_map, List.mem_range] at h
                obtain ⟨j, hj, rfl⟩ := h
                exact ⟨((t, j), OT (t, j)), List.mem_append_left _ (by simp [hj]), hm⟩
              · exact Or.inl ⟨t', h, hm⟩
            · exact Or.inr ⟨e, List.mem_append_right _ he, hm⟩
        · subst hc
          simp only
          cases idx with
          | zero =>
            obtain ⟨e, he, -, m, hm, hem⟩ := hk
            simp only [List.getElem?_cons_zero, Option.some.injEq] at he
            subst he
            exact Or.inl ⟨m, hsF rfl m (hmemF m hem (fun h => hMk0 (h ▸ hm))), hm⟩
          | succ idx =>
            rw [hO]
            refine ih (OG q) seen _ (Or.inr rfl) hsF idx ?_ ?_
            · obtain ⟨e, he, h2⟩ := hk; exact ⟨e, by simpa using he, h2⟩
            · exact cond_tail φ inS t D gu Oout OT Mk _ _ seen seen idx hC
                (fun t' _ h2 h3 => hsF rfl t' (hmemF t' h2 h3)) (fun t' h => h)
      · simp only [ht, if_false]
        have hseen : t ∈ seen := by
          rcases (hC0.2.2 t hq ht).1 with h | ⟨j', hj', -⟩
          · exact h
          · omega
        by_cases hMt : Mk t
        · exact Or.inl ⟨t, hseen, hMt⟩
        have hO : φ (OT (t, q.2)) = OG q := by
          have := (hC0.2.2 t hq ht).2 hMt; simpa [Oprime, hq, ht] using this
        simp only [hseen, if_true, transcript_probe]
        cases idx with
        | zero =>
          obtain ⟨e, he, -, m, hm, hem⟩ := hk
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          have : OT (t, q.2) = m := hφ (hO.trans hem)
          exact Or.inr ⟨_, List.mem_cons_self, by simpa [this] using hm⟩
        | succ idx =>
          have := ih (φ (OT (t, q.2))) (OT (t, q.2) :: seen) cache hc
            (fun h t' ht' => List.mem_cons_of_mem _ (hsF h t' ht')) idx
            (by rw [hO]; obtain ⟨e, he, h2⟩ := hk; exact ⟨e, by simpa using he, h2⟩)
            (by
              rw [hO]
              exact cond_tail φ inS t0 D gu Oout OT Mk _ _ seen _ idx hC
                (fun t' _ h2 _ => by
                  have : OT (t, q.2) = t' := hφ (hO.trans h2)
                  simp [this])
                (fun t' h => List.mem_cons_of_mem _ h))
          rcases this with ⟨t', ht', hm⟩ | ⟨e, he, hm⟩
          · rcases List.mem_cons.mp ht' with h | h
            · subst h; exact Or.inr ⟨_, List.mem_cons_self, hm⟩
            · exact Or.inl ⟨t', h, hm⟩
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hm⟩

end Faith

end SignFreeOracle.Separation.BNDSim

namespace SignFreeOracle.Separation.BNDGraph

open SignFreeOracle.Separation

theorem anyGraphQuery_eq_of_set {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N))
    (g : Fin N) (i : ℕ) (s : Finset (Fin N)) (hs : ∀ y, y ∈ s ↔ G.Adj (π.symm g) (π.symm y)) :
    anyGraphQuery G π (g, i) = (s.sort (· ≤ ·)).getD i g := by
  classical
  unfold anyGraphQuery
  congr 2
  ext y
  simp [hs]

theorem anyGraphQuery_spec {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N))
    (g : Fin N) (i : ℕ) :
    anyGraphQuery G π (g, i) = g ∨ G.Adj (π.symm g) (π.symm (anyGraphQuery G π (g, i))) := by
  classical
  rw [anyGraphQuery_eq_of_set G π g i (Finset.univ.filter fun y => G.Adj (π.symm g) (π.symm y))
    (by intro y; simp)]
  rw [List.getD_eq_getElem?_getD]
  rcases h : ((Finset.univ.filter fun y => G.Adj (π.symm g) (π.symm y)).sort (· ≤ ·))[i]? with _ | x
  · left; simp
  · right
    have hx := List.mem_of_getElem? h
    rw [Finset.mem_sort] at hx
    simpa using hx

theorem anyGraphQuery_congr {N : ℕ} (G : SimpleGraph (Fin N)) (π1 π2 : Equiv.Perm (Fin N))
    (g : Fin N) (i : ℕ) (h1 : π1.symm g = π2.symm g)
    (h2 : ∀ y, G.Adj (π1.symm g) y → π1 y = π2 y) :
    anyGraphQuery G π1 (g, i) = anyGraphQuery G π2 (g, i) := by
  classical
  rw [anyGraphQuery_eq_of_set G π1 g i (Finset.univ.filter fun y => G.Adj (π1.symm g) (π1.symm y))
    (by intro y; simp)]
  rw [anyGraphQuery_eq_of_set G π2 g i (Finset.univ.filter fun y => G.Adj (π1.symm g) (π1.symm y))]
  intro y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← h1]
  constructor
  · intro h
    have hh := h2 _ h
    rw [Equiv.apply_symm_apply] at hh
    have : π2.symm y = π1.symm y := by
      conv_lhs => rw [hh]
      rw [Equiv.symm_apply_apply]
    rw [this]; exact h
  · intro h
    have hh := h2 _ h
    rw [Equiv.apply_symm_apply] at hh
    have : π1.symm y = π2.symm y := by
      conv_lhs => rw [← hh]
      rw [Equiv.symm_apply_apply]
    rw [this]; exact h

theorem getD_sort_map {M N : ℕ} (φ : Fin M → Fin N) (hφ : StrictMono φ) (s : Finset (Fin M))
    (i : ℕ) (d : Fin M) :
    ((s.map ⟨φ, hφ.injective⟩).sort (· ≤ ·)).getD i (φ d) = φ ((s.sort (· ≤ ·)).getD i d) := by
  rw [← (hφ.strictMonoOn (s : Set (Fin M))).map_finsetSort]
  exact List.getD_map _ _ _

theorem range_map_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun j => l.getD j d) = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

end SignFreeOracle.Separation.BNDGraph

namespace SignFreeOracle.Separation.BNDAvg

open SignFreeOracle.Separation

variable {N M : ℕ}

theorem extensionMean_le_of_le (σ : PartialLabel N) (f g : Equiv.Perm (Fin N) → ℝ)
    (h : ∀ π, Extends σ π → f π ≤ g π) : extensionMean σ f ≤ extensionMean σ g := by
  classical
  unfold extensionMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro π hπ
  exact h π (Finset.mem_filter.mp hπ).2

theorem extensionMean_add (σ : PartialLabel N) (f g : Equiv.Perm (Fin N) → ℝ) :
    extensionMean σ (fun π => f π + g π) = extensionMean σ f + extensionMean σ g := by
  classical
  unfold extensionMean
  rw [Finset.sum_add_distrib, add_div]

theorem extensionMean_sum (σ : PartialLabel N) {ι : Type} (C : Finset ι)
    (f : ι → Equiv.Perm (Fin N) → ℝ) :
    extensionMean σ (fun π => ∑ c ∈ C, f c π) = ∑ c ∈ C, extensionMean σ (f c) := by
  classical
  unfold extensionMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem extensionMean_le_const (σ : PartialLabel N) (f : Equiv.Perm (Fin N) → ℝ) (b : ℝ)
    (h : ∀ π, Extends σ π → f π ≤ b) (hb : 0 ≤ b) : extensionMean σ f ≤ b := by
  classical
  unfold extensionMean
  rcases Nat.eq_zero_or_pos (Finset.univ.filter (Extends σ)).card with h0 | h0
  · rw [h0]; simp [hb]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc ∑ π ∈ Finset.univ.filter (Extends σ), f π
        ≤ ∑ π ∈ Finset.univ.filter (Extends σ), b :=
          Finset.sum_le_sum (fun π hπ => h π (Finset.mem_filter.mp hπ).2)
      _ = b * _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem extends_mul_iff (σ : PartialLabel N) (ι : Fin M ↪ Fin N)
    (hU : ∀ v, (σ.val v).isSome → v ∉ Set.range ι) (τ : Equiv.Perm (Fin M))
    (π : Equiv.Perm (Fin N)) :
    Extends σ (π * τ.viaFintypeEmbedding ι) ↔ Extends σ π := by
  classical
  have key : ∀ v y, σ.val v = some y → (π * τ.viaFintypeEmbedding ι) v = π v := by
    intro v y hv
    rw [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range]
    exact hU v (by simp [hv])
  constructor
  · intro h v y hv; rw [← key v y hv]; exact h v y hv
  · intro h v y hv; rw [key v y hv]; exact h v y hv

theorem extensionMean_invariant (σ : PartialLabel N) (ι : Fin M ↪ Fin N)
    (hU : ∀ v, (σ.val v).isSome → v ∉ Set.range ι) (f : Equiv.Perm (Fin N) → ℝ) :
    extensionMean σ f = extensionMean σ
      (fun π => permMean (fun τ : Equiv.Perm (Fin M) => f (π * τ.viaFintypeEmbedding ι))) := by
  classical
  have hs : ∀ τ : Equiv.Perm (Fin M),
      ∑ π ∈ Finset.univ.filter (Extends σ), f (π * τ.viaFintypeEmbedding ι) =
        ∑ π ∈ Finset.univ.filter (Extends σ), f π := by
    intro τ
    apply Finset.sum_nbij' (fun π => π * τ.viaFintypeEmbedding ι)
      (fun π => π * (τ.viaFintypeEmbedding ι)⁻¹)
    · intro π hπ
      have hπ' : Extends σ π := by simpa using hπ
      simpa using (extends_mul_iff σ ι hU τ π).mpr hπ'
    · intro π hπ
      have hπ' : Extends σ π := by simpa using hπ
      have : Extends σ (π * (τ.viaFintypeEmbedding ι)⁻¹) := by
        rw [← extends_mul_iff σ ι hU τ]; simpa using hπ'
      simpa using this
    · intro π _; simp
    · intro π _; simp
    · intro π _; rfl
  unfold extensionMean permMean
  congr 1
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Equiv.Perm (Fin M)) : ℝ) ≠ 0 := by positivity
  field_simp

end SignFreeOracle.Separation.BNDAvg

namespace SignFreeOracle.Separation.BNDCopy

open SignFreeOracle.Separation BNDSim BNDGraph BNDAvg DynOracleConn

theorem mem_take_idx {α : Type} (H : List α) (j : ℕ) (x : α) (h : x ∈ H.take j) :
    ∃ j' < j, H[j']? = some x := by
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp h
  have hlt : j' < (H.take j).length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj'; cases hj'
  simp only [List.length_take] at hlt
  exact ⟨j', by omega, by rwa [List.getElem?_take_of_lt (by omega)] at hj'⟩

def HitC {N M : ℕ} (Y : SimpleGraph (Fin N)) (mk : Fin M → Prop) (ι : Fin M → Fin N)
    (Bd : Set (Fin N)) (seed : Set (Fin N)) (Pg : Equiv.Perm (Fin N))
    (H : List ((Fin N × ℕ) × Fin N)) : Prop :=
  ¬ FreshNonisolated Y Pg seed H ∧ ∃ (k : ℕ) (e : (Fin N × ℕ) × Fin N), H[k]? = some e ∧
    (∃ m, mk m ∧ e.2 = Pg (ι m)) ∧
    ∀ j < k, ∀ e' : (Fin N × ℕ) × Fin N, H[j]? = some e' → Pg.symm e'.2 ∉ Bd

def TreeEv {M : ℕ} (mk : Fin M → Prop) (r0 : Fin M) (πT : Equiv.Perm (Fin M))
    (history : List ((Fin M × ℕ) × Fin M)) : Prop :=
  mk (πT.symm (πT r0)) ∨ ∃ e ∈ history, mk (πT.symm e.1.1) ∨ mk (πT.symm e.2)

section Step

variable {N M : ℕ} (Y : SimpleGraph (Fin N)) (TG : SimpleGraph (Fin M)) (mk : Fin M → Prop)
  (r0 : Fin M) (U W Bd : Set (Fin N)) (ι : Fin M → Fin N) (par : Fin N) (seed : Set (Fin N))
  (π : Equiv.Perm (Fin N)) (φ : Fin M → Fin N) (inS : Fin N → Option (Fin M))
  (glue : Equiv.Perm (Fin M) → Equiv.Perm (Fin N))

noncomputable def OoutC (t0 : Fin M) : Fin N × ℕ → Fin N :=
  anyGraphQuery Y (glue (Equiv.swap t0 r0))

noncomputable def Dr : ℕ := by
  classical
  exact (Finset.univ.filter fun j => TG.Adj r0 j).card

theorem step3
    (hmk0 : ¬ mk r0) (hinj : Function.Injective ι) (hιU : ∀ i, ι i ∉ U)
    (hιne : ∀ i, ∃ y, Y.Adj (ι i) y)
    (hnb : ∀ i, i ≠ r0 → ¬ mk i → ∀ y, (Y.Adj (ι i) y ↔ ∃ j, TG.Adj i j ∧ y = ι j))
    (hroot : ∀ y, (Y.Adj (ι r0) y ↔ y = par ∨ ∃ j, TG.Adj r0 j ∧ y = ι j))
    (hpar : ∀ i, par ≠ ι i)
    (hWsep : ∀ x ∈ W, (∀ i, x ≠ ι i) → ∀ i, Y.Adj x (ι i) → i = r0)
    (hUW : ∀ x ∈ U, x ∈ W ∨ ∀ y, ¬ Y.Adj x y)
    (hWcl : ∀ x ∈ W, ∀ y, Y.Adj x y → y ∈ W ∨ y ∈ Bd)
    (hφ : StrictMono φ) (hinS : ∀ g t, inS g = some t ↔ φ t = g)
    (hout : ∀ x, (∀ i, x ≠ ι i) → ∀ t, φ t ≠ π x)
    (hg1 : ∀ πT i, glue πT (ι i) = φ (πT i))
    (hg2 : ∀ πT x, (∀ i, x ≠ ι i) → glue πT x = π x)
    (hseed : ∀ πT x, x ∈ seed → (glue πT).symm x ∈ U)
    (πT : Equiv.Perm (Fin M)) (P : @GT N)
    (hit : HitC Y mk ι Bd seed (glue πT) (P.transcript (anyGraphQuery Y (glue πT)))) :
    TreeEv mk r0 πT ((simT φ inS (πT r0) (Dr TG r0) (π par) (OoutC Y r0 glue (πT r0)) [] none P).transcript
      (anyGraphQuery TG πT)) := by
  classical
  set Pg := glue πT with hPg
  set t0 := πT r0 with ht0
  set OG := anyGraphQuery Y Pg with hOG
  set OT := anyGraphQuery TG πT with hOT
  set H := P.transcript OG with hH
  set D := Dr TG r0 with hD
  set gu := π par with hgu
  set Oout := OoutC Y r0 glue t0 with hOout
  obtain ⟨hnf, k, ek, hek, ⟨m, hm, hem⟩, hbd⟩ := hit
  have hφi : Function.Injective φ := hφ.injective

  have hPgsymm_ι : ∀ i, Pg.symm (φ (πT i)) = ι i := by
    intro i; rw [← hg1 πT i, Equiv.symm_apply_apply]
  have hentry : ∀ e ∈ H, e.2 = OG e.1 := mem_transcript_ans P OG
  have hnotfresh : ∀ j e, H[j]? = some e → e.1.1 ∈ seed ∨ (∃ old ∈ H.take j, e.1.1 = old.2) ∨
      ∀ v, ¬ Y.Adj (Pg.symm e.1.1) v := by
    intro j e he
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, ⟨v, hv⟩⟩ := hc
    exact hnf ⟨j, e, he, h1, fun old ho heq => h2 old ho heq, v, hv⟩

  have hnone_iff : ∀ g, inS g = none ↔ ∀ i, Pg.symm g ≠ ι i := by
    intro g
    constructor
    · intro h i hi
      have : g = φ (πT i) := by rw [← hg1 πT i, ← hi, Equiv.apply_symm_apply]
      have := (hinS g (πT i)).mpr this.symm
      rw [h] at this; cases this
    · intro h
      rcases hq : inS g with _ | t
      · rfl
      · exfalso
        have := (hinS g t).mp hq
        apply h (πT.symm t)
        rw [← this, ← hPgsymm_ι (πT.symm t), Equiv.apply_symm_apply]

  have claim1 : ∀ j, j ≤ k → ∀ e, H[j]? = some e →
      Pg.symm e.1.1 ∈ W ∨ ∀ y, ¬ Y.Adj (Pg.symm e.1.1) y := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj e he
      rcases hnotfresh j e he with h | ⟨old, ho, heq⟩ | h
      · exact hUW _ (hseed πT _ h)
      · obtain ⟨j', hj', hold⟩ := mem_take_idx H j old ho
        have hold2 := hentry old (List.mem_of_getElem? hold)
        rcases anyGraphQuery_spec Y Pg old.1.1 old.1.2 with h1 | h1
        · rw [heq, hold2]
          have : OG old.1 = old.1.1 := h1
          rw [this]; exact ih j' hj' (by omega) old hold
        · rcases ih j' hj' (by omega) old hold with hw | hiso
          · rcases hWcl _ hw _ h1 with h2 | h2
            · left; rw [heq, hold2]; exact h2
            · exfalso
              exact hbd j' (by omega) old hold (by rw [hold2]; exact h2)
          · exact absurd h1 (hiso _)
      · exact Or.inr h

  have hG1 : ∀ j, j ≤ k → ∀ e, H[j]? = some e → inS e.1.1 = none →
      Oout e.1 = e.2 ∧ ∀ t, e.2 = φ t → t = t0 := by
    intro j hj e he hn
    have hx := (hnone_iff _).mp hn
    have he2 := hentry e (List.mem_of_getElem? he)
    have hagree : ∀ y, Y.Adj (Pg.symm e.1.1) y → glue (Equiv.swap t0 r0) y = Pg y := by
      intro y hy
      by_cases hyr : ∃ i, y = ι i
      · obtain ⟨i, rfl⟩ := hyr
        rcases claim1 j hj e he with hw | hiso
        · have hir := hWsep _ hw hx i hy
          rw [hir, hg1, hg1, Equiv.swap_apply_right]
        · exact absurd hy (hiso _)
      · push Not at hyr
        rw [hg2 _ _ (fun i h => hyr i h), hg2 _ _ (fun i h => hyr i h)]
    have hsymm : (glue (Equiv.swap t0 r0)).symm e.1.1 = Pg.symm e.1.1 := by
      apply (glue (Equiv.swap t0 r0)).injective
      rw [Equiv.apply_symm_apply, hg2 _ _ hx, ← hg2 πT _ hx, Equiv.apply_symm_apply]
    refine ⟨?_, ?_⟩
    · rw [he2]
      show anyGraphQuery Y (glue (Equiv.swap t0 r0)) (e.1.1, e.1.2) = anyGraphQuery Y Pg (e.1.1, e.1.2)
      apply anyGraphQuery_congr _ _ _ _ _ hsymm
      intro y hy; rw [hsymm] at hy; exact hagree y hy
    · intro t ht
      rcases anyGraphQuery_spec Y Pg e.1.1 e.1.2 with h1 | h1
      · exfalso
        have : φ t = Pg (Pg.symm e.1.1) := by
          rw [Equiv.apply_symm_apply, ← ht, he2]; exact h1
        rw [hg2 πT _ hx] at this
        exact hout _ hx t this
      · have h1' : Y.Adj (Pg.symm e.1.1) (Pg.symm e.2) := by rw [he2]; exact h1
        by_cases hyr : ∃ i, Pg.symm e.2 = ι i
        · obtain ⟨i, hi⟩ := hyr
          rcases claim1 j hj e he with hw | hiso
          · have hir := hWsep _ hw hx i (hi ▸ h1')
            rw [hir] at hi
            have : e.2 = φ t0 := by rw [← hg1 πT r0, ← hi, Equiv.apply_symm_apply]
            exact hφi (ht.symm.trans this)
          · exact absurd h1' (hiso _)
        · push Not at hyr
          exfalso
          have : φ t = π (Pg.symm e.2) := by
            rw [← hg2 πT _ hyr, Equiv.apply_symm_apply]; exact ht.symm
          exact hout _ hyr t this

  set sT : Fin M → Finset (Fin M) := fun t =>
    Finset.univ.filter fun y => TG.Adj (πT.symm t) (πT.symm y) with hsT
  have hOT : ∀ t i, OT (t, i) = ((sT t).sort (· ≤ ·)).getD i t := by
    intro t i
    exact anyGraphQuery_eq_of_set TG πT t i (sT t) (by intro y; simp [hsT])
  have hcardD : (sT t0).card = D := by
    have : sT t0 = (Finset.univ.filter fun j => TG.Adj r0 j).map πT.toEmbedding := by
      ext y
      simp only [hsT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply, ht0, Equiv.symm_apply_apply]
      constructor
      · intro h; exact ⟨πT.symm y, h, by simp⟩
      · rintro ⟨j, hj, rfl⟩; simpa using hj
    rw [this, Finset.card_map, hD, Dr]
  have hsF : (fl t0 OT D).toFinset = sT t0 := by
    have : fl t0 OT D = (sT t0).sort (· ≤ ·) := by
      unfold fl
      simp_rw [hOT]
      rw [← hcardD, ← Finset.length_sort (· ≤ ·)]
      exact range_map_getD _ _
    rw [this, Finset.sort_toFinset]
  have hgu' : ∀ t, φ t ≠ gu := fun t => hout par hpar t
  have hPgpar : Pg par = gu := hg2 πT par hpar

  have hG2 : ∀ e ∈ H, inS e.1.1 = some t0 → Oprime φ inS t0 D gu Oout OT e.1 = e.2 := by
    intro e he hq
    have hg : φ t0 = e.1.1 := (hinS _ _).mp hq
    have hO : Oprime φ inS t0 D gu Oout OT e.1 = rootAns φ t0 gu (sT t0) e.1.2 := by
      simp only [Oprime, hq, if_true, hsF]
    rw [hO, hentry e he]
    show _ = anyGraphQuery Y Pg (e.1.1, e.1.2)
    rw [anyGraphQuery_eq_of_set Y Pg e.1.1 e.1.2 (insert gu ((sT t0).image φ))]
    · rw [← hg]; unfold rootAns; rfl
    · intro y
      rw [← hg, ht0, hPgsymm_ι r0, hroot]
      simp only [Finset.mem_insert, Finset.mem_image, hsT, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.symm_apply_apply]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · left; rw [← hPgpar, Equiv.symm_apply_apply]
        · right
          refine ⟨πT.symm t, ht, ?_⟩
          have := hPgsymm_ι (πT.symm t)
          rwa [Equiv.apply_symm_apply] at this
      · rintro (h | ⟨j, hj, h⟩)
        · left; rw [← hPgpar, ← h, Equiv.apply_symm_apply]
        · right
          refine ⟨πT j, by simpa using hj, ?_⟩
          rw [← hg1, ← h, Equiv.apply_symm_apply]

  have hG3 : ∀ j, j ≤ k → ∀ e, H[j]? = some e → ∀ t, inS e.1.1 = some t → t ≠ t0 →
      ((t ∈ ([] : List (Fin M))) ∨ ∃ j' < j, ∃ e', H[j']? = some e' ∧ inS e'.1.1 ≠ none ∧ e'.2 = φ t) ∧
      (¬ mk (πT.symm t) → Oprime φ inS t0 D gu Oout OT e.1 = e.2) := by
    intro j hj e he t hq htt
    have hg : φ t = e.1.1 := (hinS _ _).mp hq
    have hx : Pg.symm e.1.1 = ι (πT.symm t) := by
      rw [← hg]; have := hPgsymm_ι (πT.symm t); rwa [Equiv.apply_symm_apply] at this
    have hir : πT.symm t ≠ r0 := by
      intro h; apply htt; rw [ht0, ← h, Equiv.apply_symm_apply]
    refine ⟨Or.inr ?_, ?_⟩
    · rcases hnotfresh j e he with h | ⟨old, ho, heq⟩ | h
      · exact absurd (hx ▸ hseed πT _ h) (hιU _)
      · obtain ⟨j', hj', hold⟩ := mem_take_idx H j old ho
        refine ⟨j', hj', old, hold, ?_, by rw [← heq, hg]⟩
        intro hn
        have := (hG1 j' (by omega) old hold hn).2 t (by rw [← heq, hg])
        exact htt this
      · obtain ⟨y, hy⟩ := hιne (πT.symm t)
        exact absurd (hx ▸ hy) (h y)
    · intro hmk
      have hO : Oprime φ inS t0 D gu Oout OT e.1 = φ (OT (t, e.1.2)) := by
        simp only [Oprime, hq, htt, if_false]
      rw [hO, hentry e (List.mem_of_getElem? he), hOT]
      show _ = anyGraphQuery Y Pg (e.1.1, e.1.2)
      rw [anyGraphQuery_eq_of_set Y Pg e.1.1 e.1.2 ((sT t).map ⟨φ, hφi⟩), ← hg,
        getD_sort_map φ hφ]
      intro y
      rw [hx, hnb _ hir hmk]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, hsT, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t', ht', rfl⟩
        refine ⟨πT.symm t', ht', ?_⟩
        have := hPgsymm_ι (πT.symm t'); rwa [Equiv.apply_symm_apply] at this
      · rintro ⟨j', hj', h⟩
        refine ⟨πT j', by simpa using hj', ?_⟩
        rw [← hg1, ← h, Equiv.apply_symm_apply]

  have hk : ∃ e, H[k]? = some e ∧ inS e.1.1 ≠ none ∧ ∃ m', mk (πT.symm m') ∧ e.2 = φ m' := by
    refine ⟨ek, hek, ?_, πT m, by simpa using hm, by rw [hem, hg1]⟩
    intro hn
    have := (hG1 k le_rfl ek hek hn).2 (πT m) (by rw [hem, hg1])
    rw [ht0] at this
    exact hmk0 (πT.injective this ▸ hm)
  have hC : Cond φ inS t0 D gu Oout OT (fun t => mk (πT.symm t)) H [] k := by
    intro j hj e he
    refine ⟨fun hn => ?_, hG2 e (List.mem_of_getElem? he), hG3 j hj e he⟩
    obtain ⟨h1, h2⟩ := hG1 j hj e he hn
    refine ⟨?_, h2⟩
    simp only [Oprime, hn]; exact h1
  rcases simT_faith φ inS t0 D gu Oout OT hφi hgu' (fun t => mk (πT.symm t))
      (by simpa [ht0] using hmk0) OG P [] none (Or.inl rfl) (fun h => by cases h) k hk hC with
    ⟨t, ht, _⟩ | ⟨e, he, hm'⟩
  · cases ht
  · exact Or.inr ⟨e, he, Or.inr hm'⟩

end Step

end SignFreeOracle.Separation.BNDCopy

namespace SignFreeOracle.Separation.BNDCopy

open SignFreeOracle.Separation BNDSim BNDGraph BNDAvg DynOracleConn

theorem permMean_mono {M : ℕ} (f g : Equiv.Perm (Fin M) → ℝ) (h : ∀ π, f π ≤ g π) :
    permMean f ≤ permMean g := by
  unfold permMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => h π) (by positivity)

theorem permMean_reindex {M : ℕ} (f : Equiv.Perm (Fin M) → ℝ) (ρ : Equiv.Perm (Fin M)) :
    permMean f = permMean (fun πT => f (ρ⁻¹ * πT)) := by
  unfold permMean
  congr 1
  exact (Fintype.sum_equiv (Equiv.mulLeft ρ⁻¹) _ _ (fun x => rfl)).symm

theorem copy_bound {N M : ℕ} (Y : SimpleGraph (Fin N)) (TG : SimpleGraph (Fin M)) (mk : Fin M → Prop)
    (r0 : Fin M) (U W Bd : Set (Fin N)) (ι : Fin M → Fin N) (par : Fin N)
    (hmk0 : ¬ mk r0) (hinj : Function.Injective ι) (hιU : ∀ i, ι i ∉ U)
    (hιne : ∀ i, ∃ y, Y.Adj (ι i) y)
    (hnb : ∀ i, i ≠ r0 → ¬ mk i → ∀ y, (Y.Adj (ι i) y ↔ ∃ j, TG.Adj i j ∧ y = ι j))
    (hroot : ∀ y, (Y.Adj (ι r0) y ↔ y = par ∨ ∃ j, TG.Adj r0 j ∧ y = ι j))
    (hpar : ∀ i, par ≠ ι i)
    (hWsep : ∀ x ∈ W, (∀ i, x ≠ ι i) → ∀ i, Y.Adj x (ι i) → i = r0)
    (hUW : ∀ x ∈ U, x ∈ W ∨ ∀ y, ¬ Y.Adj x y)
    (hWcl : ∀ x ∈ W, ∀ y, Y.Adj x y → y ∈ W ∨ y ∈ Bd)
    (σ : PartialLabel N) (hσ : ∀ v, (σ.val v).isSome ↔ v ∈ U)
    (q : ℕ) (A : RandomQuery (Fin N × ℕ) (Fin N) (Finset (Fin N))) (hA : A.budget q)
    (X : ℝ) (hX0 : 0 ≤ X)
    (hhit : ∀ A' : RandomQuery (Fin M × ℕ) (Fin M) (Fin M), A'.budget (q + Dr TG r0) →
      RootLocal TG A' r0 →
      permMean (fun πT => traceProbability A' (anyGraphQuery TG πT) (πT r0) (TreeEv mk r0 πT)) ≤ X) :
    extensionMean σ (fun Pg => traceProbability A (anyGraphQuery Y Pg) (fixedSeed σ)
      (HitC Y mk ι Bd (fixedSeed σ : Set (Fin N)) Pg)) ≤ X := by
  classical
  set ιe : Fin M ↪ Fin N := ⟨ι, hinj⟩ with hιe
  have hU' : ∀ v, (σ.val v).isSome → v ∉ Set.range ιe := by
    rintro v hv ⟨i, rfl⟩
    exact hιU i ((hσ _).mp hv)
  rw [extensionMean_invariant σ ιe hU']
  apply extensionMean_le_const _ _ X _ hX0
  intro π hπ

  set SD : Finset (Fin N) := Finset.univ.image (fun i => π (ι i)) with hSD
  have hcard : SD.card = M := by
    rw [hSD, Finset.card_image_of_injective _ (show Function.Injective (fun i => π (ι i)) from
      π.injective.comp hinj), Finset.card_univ, Fintype.card_fin]
  set e := SD.orderIsoOfFin hcard with he
  set φ : Fin M → Fin N := fun t => (e t).val with hφdef
  have hφ : StrictMono φ := fun a b hab => by
    simp only [hφdef]; exact e.strictMono hab
  have hφmem : ∀ t, φ t ∈ SD := fun t => (e t).2
  set inS : Fin N → Option (Fin M) := fun g => if h : g ∈ SD then some (e.symm ⟨g, h⟩) else none
    with hinSdef
  have hinS : ∀ g t, inS g = some t ↔ φ t = g := by
    intro g t
    simp only [hinSdef]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; simp [hφdef]
      · rintro rfl; simp [hφdef]
    · simp only [false_iff]
      rintro rfl; exact h (hφmem t)
  have hout : ∀ x, (∀ i, x ≠ ι i) → ∀ t, φ t ≠ π x := by
    intro x hx t ht
    have := hφmem t
    rw [ht, hSD, Finset.mem_image] at this
    obtain ⟨i, -, hi⟩ := this
    exact hx i (π.injective hi).symm

  have hmemπ : ∀ i, π (ι i) ∈ SD := fun i => by simp [hSD]
  set ρf : Fin M → Fin M := fun i => e.symm ⟨π (ι i), hmemπ i⟩ with hρf
  have hρinj : Function.Injective ρf := by
    intro a b hab
    simp only [hρf] at hab
    have := congrArg Subtype.val (e.symm.injective hab)
    exact hinj (π.injective this)
  set ρ : Equiv.Perm (Fin M) := Equiv.ofBijective ρf (Finite.injective_iff_bijective.mp hρinj)
    with hρ
  have hφρ : ∀ i, φ (ρ i) = π (ι i) := by
    intro i; simp [hρ, hρf, hφdef]
  set glue : Equiv.Perm (Fin M) → Equiv.Perm (Fin N) :=
    fun πT => π * (ρ⁻¹ * πT).viaFintypeEmbedding ιe with hglue
  have hg1 : ∀ πT i, glue πT (ι i) = φ (πT i) := by
    intro πT i
    simp only [hglue, Equiv.Perm.mul_apply]
    have : ι i = ιe i := rfl
    rw [this, Equiv.Perm.viaFintypeEmbedding_apply_image]
    simp only [hιe, Function.Embedding.coeFn_mk, Equiv.Perm.mul_apply]
    rw [← hφρ]; simp
  have hg2 : ∀ πT x, (∀ i, x ≠ ι i) → glue πT x = π x := by
    intro πT x hx
    simp only [hglue, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range]
    rintro ⟨i, hi⟩; exact hx i hi.symm
  have hseed : ∀ πT x, x ∈ (fixedSeed σ : Set (Fin N)) → (glue πT).symm x ∈ U := by
    intro πT x hx
    have hext : Extends σ (glue πT) := (extends_mul_iff σ ιe hU' _ π).mpr hπ
    simp only [fixedSeed, Finset.coe_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨v, hv⟩ := hx
    have := hext v x hv
    rw [← this, Equiv.symm_apply_apply]
    exact (hσ v).mp (by simp [hv])

  rw [permMean_reindex _ ρ]
  set Ac : RandomQuery (Fin M × ℕ) (Fin M) (Fin M) :=
    ⟨A.coins, fun t0 r => simT φ inS t0 (Dr TG r0) (π par) (OoutC Y r0 glue t0) [] none
      (A.tree (fixedSeed σ) r)⟩ with hAc
  refine le_trans (permMean_mono _
    (fun πT => traceProbability Ac (anyGraphQuery TG πT) (πT r0) (TreeEv mk r0 πT)) ?_) ?_
  · intro πT
    show traceProbability A (anyGraphQuery Y (glue πT)) (fixedSeed σ) _ ≤ _
    unfold traceProbability
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact step3 Y TG mk r0 U W Bd ι par (fixedSeed σ : Set (Fin N)) π φ inS glue hmk0 hinj hιU
        hιne hnb hroot hpar hWsep hUW hWcl hφ hinS hout hg1 hg2 hseed πT _ hr)
  · apply hhit
    · intro input r O
      have := simT_cost φ inS input (Dr TG r0) (π par) (OoutC Y r0 glue input) O
        (A.tree (fixedSeed σ) r) [] none (Or.inl rfl)
      have h2 := hA (fixedSeed σ) r (Oprime φ inS input (Dr TG r0) (π par) (OoutC Y r0 glue input) O)
      simp only [if_true] at this
      show (simT φ inS input (Dr TG r0) (π par) (OoutC Y r0 glue input) [] none
        (A.tree (fixedSeed σ) r)).cost O ≤ q + Dr TG r0
      omega
    · intro πT r k e' he'
      have := GoodL_index (πT r0) _ [] (simT_good φ inS (πT r0) (Dr TG r0) (π par)
        (OoutC Y r0 glue (πT r0)) (anyGraphQuery TG πT) (A.tree (fixedSeed σ) r) [] none []
        (by simp)) k e' he'
      simpa using this

end SignFreeOracle.Separation.BNDCopy

namespace SignFreeOracle.Separation.BNDArith

open SignFreeOracle.Separation

theorem L_ge_one (n : ℕ) (hn : 2 ≤ n) : 1 ≤ logN n := by
  unfold logN
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simp only [Real.rpow_one]; exact_mod_cast hn

theorem two_rpow_L (n : ℕ) (hn : 0 < n) : (2 : ℝ) ^ logN n = n := by
  unfold logN; exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem L_le_n (n : ℕ) (hn : 1 ≤ n) : logN n ≤ n := by
  unfold logN
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have : (n : ℝ) < 2 ^ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
  linarith

theorem sqrt_cast (n : ℕ) (hsq : Nat.sqrt n * Nat.sqrt n = n) : ((Nat.sqrt n : ℕ) : ℝ) = Real.sqrt n := by
  rw [show (n : ℝ) = (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) by exact_mod_cast hsq.symm,
    Real.sqrt_mul_self (by positivity)]

theorem logsqrt (n : ℕ) (hn : 2 ^ 28 ≤ n) : 20 * logN n ≤ Real.sqrt n := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set a := (n : ℝ) ^ ((1 : ℝ) / 4) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha4 : a ^ 4 = n := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hsq : Real.sqrt n = a ^ 2 := by
    rw [← ha4]; rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hlog : Real.log n ≤ 4 * a := by
    have := Real.log_le_rpow_div hn0 (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [← ha] at this; linarith [show a / (1 / 4) = 4 * a by ring]
  have hl2 := Real.log_two_gt_d9
  have hL : logN n ≤ 6 * a := by
    unfold logN
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have ha120 : 120 ≤ a := by
    by_contra hc
    push Not at hc
    have : a ^ 4 < 120 ^ 4 := by
      exact pow_lt_pow_left₀ hc ha0 (by norm_num)
    rw [ha4] at this
    have : (2 : ℝ) ^ 28 ≤ n := by exact_mod_cast hn
    norm_num at *; linarith
  rw [hsq]; nlinarith

theorem girth_arith (n : ℕ) (hn : 2 ^ 28 ≤ n) (hsq : Nat.sqrt n * Nat.sqrt n = n) (r : ℕ)
    (hr : (r : ℝ) = 2 * (10 * (n : ℝ) ^ 2 * logN n) + 3) (c : ℕ) (hc1 : 1 ≤ c)
    (hc : c ≤ 2 ^ Nat.sqrt n) :
    4 * (r : ℝ) * Real.logb 2 (2 * r * (c : ℝ)) + 4 ≤
      100 * (n : ℝ) ^ 2 * Real.sqrt n * logN n := by
  have hn1 : (2 : ℝ) ^ 28 ≤ n := by exact_mod_cast hn
  have hL1 := L_ge_one n (by omega)
  have hLn := L_le_n n (by omega)
  set L := logN n with hLdef
  set s := Real.sqrt n with hs
  have hs20 : 20 * L ≤ s := logsqrt n hn
  have hs1 : 1 ≤ s := by nlinarith
  have hsn : s ^ 2 = n := Real.sq_sqrt (by positivity)
  have hr0 : (0 : ℝ) < r := by rw [hr]; positivity
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc : Real.logb 2 c ≤ s := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hc0, hs, ← sqrt_cast n hsq, Real.rpow_natCast]
    exact_mod_cast hc
  have h2r : 2 * (r : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h64 : 64 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      rw [show (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hnL : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 := by
      rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n by ring]
      exact mul_le_mul_of_nonneg_left hLn (by positivity)
    rw [hr]; nlinarith
  have hlog2r : Real.logb 2 (2 * r) ≤ 4 * L := by
    calc Real.logb 2 (2 * r) ≤ Real.logb 2 ((n : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2r
      _ = 4 * L := by
          rw [hLdef, logN, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
          norm_num
  have hsplit : Real.logb 2 (2 * r * (c : ℝ)) = Real.logb 2 (2 * r) + Real.logb 2 c :=
    Real.logb_mul (by positivity) (by positivity)
  rw [hsplit]
  have hb : Real.logb 2 (2 * r) + Real.logb 2 c ≤ 4 * L + s := by linarith
  have hn64 : (64 : ℝ) ≤ n := by linarith
  calc 4 * (r : ℝ) * (Real.logb 2 (2 * r) + Real.logb 2 c) + 4
      ≤ 4 * r * (4 * L + s) + 4 := by nlinarith
    _ = 4 * (2 * (10 * (n : ℝ) ^ 2 * L) + 3) * (4 * L + s) + 4 := by rw [hr]
    _ ≤ 100 * (n : ℝ) ^ 2 * s * L := by
        have h1 : 320 * (n : ℝ) ^ 2 * L ^ 2 ≤ 16 * (n : ℝ) ^ 2 * L * s := by
          have : 0 ≤ 16 * (n : ℝ) ^ 2 * L := by positivity
          nlinarith
        have h2 : 48 * L + 12 * s + 4 ≤ 4 * (n : ℝ) ^ 2 * s * L := by
          have hsL : 1 ≤ s * L := by nlinarith
          have : 64 * 64 ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith
        nlinarith

theorem final_arith (n : ℕ) (hn : 2 ^ 28 ≤ n) (hsq : Nat.sqrt n * Nat.sqrt n = n) (r : ℕ)
    (hr : (r : ℝ) = 2 * (10 * (n : ℝ) ^ 2 * logN n) + 3) (q : ℕ) (hq : q < 2 ^ Nat.sqrt n)
    (K : ℕ) (hK : K ≤ n * (2 * r * 2 ^ Nat.sqrt n)) (a b : ℝ)
    (ha : a ≤ q * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2))
    (hb : b ≤ K * (2 : ℝ) ^ (-2 * (n : ℝ) * logN n)) :
    a + b ≤ (2 : ℝ) ^ (-(n : ℝ) * logN n) / 2 := by
  have hn1 : (2 : ℝ) ^ 28 ≤ n := by exact_mod_cast hn
  have hL1 := L_ge_one n (by omega)
  have hLn := L_le_n n (by omega)
  set L := logN n with hLdef
  set s := ((Nat.sqrt n : ℕ) : ℝ) with hs
  have hss : s = Real.sqrt n := sqrt_cast n hsq
  have hsn : s ^ 2 = n := by rw [hss]; exact Real.sq_sqrt (by positivity)
  have hs20 : 20 * L ≤ s := hss ▸ logsqrt n hn
  have hs1 : 1 ≤ s := by nlinarith
  have hn64 : (64 : ℝ) ≤ n := by linarith
  have hsn' : s ≤ n := by nlinarith

  have hq' : (q : ℝ) ≤ (2 : ℝ) ^ s := by
    rw [hs, Real.rpow_natCast]; exact_mod_cast hq.le
  have h1 : (q : ℝ) * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * L ^ 2) ≤ (2 : ℝ) ^ (-(n : ℝ) * L) / 4 := by
    calc (q : ℝ) * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * L ^ 2)
        ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * L ^ 2) :=
          mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = (2 : ℝ) ^ (s + -2 * (n : ℝ) ^ 3 * L ^ 2) := by rw [Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * L + -2) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (n : ℝ) * L ≤ (n : ℝ) ^ 3 * L ^ 2 := by
            have h3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
            have hL2 : L ≤ L ^ 2 := by nlinarith
            calc (n : ℝ) * L ≤ (n : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right h3 (by linarith)
              _ ≤ (n : ℝ) ^ 3 * L ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
          nlinarith
      _ = (2 : ℝ) ^ (-(n : ℝ) * L) / 4 := by
          rw [Real.rpow_add (by norm_num)]; norm_num; ring

  have hK' : (K : ℝ) ≤ n * (2 * r * (2 : ℝ) ^ s) := by
    rw [hs, Real.rpow_natCast]; exact_mod_cast hK
  have h2r : 2 * (r : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h64 : 64 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      rw [show (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hnL : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 := by
      rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n by ring]
      exact mul_le_mul_of_nonneg_left hLn (by positivity)
    rw [hr]; nlinarith
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (two_rpow_L n (by omega)).symm
  have hbig : (n : ℝ) * (2 * r * (2 : ℝ) ^ s) * 4 ≤ (2 : ℝ) ^ ((n : ℝ) * L) := by
    calc (n : ℝ) * (2 * r * (2 : ℝ) ^ s) * 4 ≤ (n : ℝ) * ((n : ℝ) ^ 4 * (2 : ℝ) ^ s) * 4 := by
          gcongr
      _ = (2 : ℝ) ^ (L + 4 * L + s + 2) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
            show (4 : ℝ) * L = L * (4 : ℕ) by push_cast; ring, Real.rpow_mul (by norm_num),
            ← hnL, Real.rpow_natCast]
          norm_num; ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * L) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : s + 7 ≤ (n : ℝ) := by nlinarith
          nlinarith
  have h2 : (K : ℝ) * (2 : ℝ) ^ (-2 * (n : ℝ) * L) ≤ (2 : ℝ) ^ (-(n : ℝ) * L) / 4 := by
    have hX : (2 : ℝ) ^ (-2 * (n : ℝ) * L) = (2 : ℝ) ^ (-(n : ℝ) * L) * ((2 : ℝ) ^ ((n : ℝ) * L))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [hX]
    have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * L) := by positivity
    have hpos2 : 0 < (2 : ℝ) ^ (-(n : ℝ) * L) := by positivity
    calc (K : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) * L) * ((2 : ℝ) ^ ((n : ℝ) * L))⁻¹)
        ≤ ((n : ℝ) * (2 * r * (2 : ℝ) ^ s)) * ((2 : ℝ) ^ (-(n : ℝ) * L) * ((2 : ℝ) ^ ((n : ℝ) * L))⁻¹) :=
          mul_le_mul_of_nonneg_right hK' (by positivity)
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * L) / 4 := by
          rw [show ((n : ℝ) * (2 * r * (2 : ℝ) ^ s)) * ((2 : ℝ) ^ (-(n : ℝ) * L) *
              ((2 : ℝ) ^ ((n : ℝ) * L))⁻¹) = ((n : ℝ) * (2 * r * (2 : ℝ) ^ s) * 4) *
              ((2 : ℝ) ^ ((n : ℝ) * L))⁻¹ * ((2 : ℝ) ^ (-(n : ℝ) * L) / 4) by ring]
          have : ((n : ℝ) * (2 * r * (2 : ℝ) ^ s) * 4) * ((2 : ℝ) ^ ((n : ℝ) * L))⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ hpos]; linarith
          calc _ ≤ 1 * ((2 : ℝ) ^ (-(n : ℝ) * L) / 4) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = _ := one_mul _
  linarith

end SignFreeOracle.Separation.BNDArith

namespace SignFreeOracle.Separation.BNDMain

open SignFreeOracle.Separation BNDSim BNDGraph BNDAvg BNDCopy BNDArith DynOracleConn

theorem hit_split {N M : ℕ} {I : Type} (Y : SimpleGraph (Fin N)) (mk : Fin M → Prop)
    (ι : I → Fin M → Fin N) (C : Finset I) (Bd W U seed : Set (Fin N)) (π : Equiv.Perm (Fin N))
    (H : List ((Fin N × ℕ) × Fin N))
    (hseedU : ∀ x ∈ seed, π.symm x ∈ U) (hUW : ∀ x ∈ U, x ∈ W ∨ ∀ y, ¬ Y.Adj x y)
    (hWbd : ∀ x ∈ W, x ∉ Bd) (hbdcov : ∀ x ∈ Bd, ∃ c ∈ C, ∃ i, mk i ∧ x = ι c i)
    (hne : ∀ c ∈ C, ∀ i, ∃ y, Y.Adj (ι c i) y)
    (hE : ∃ e ∈ H, π.symm e.1.1 ∈ Bd) (hnf : ¬ FreshNonisolated Y π seed H) :
    ∃ c ∈ C, HitC Y mk (ι c) Bd seed π H := by
  classical
  have hnoniso : ∀ x ∈ Bd, ∃ y, Y.Adj x y := by
    intro x hx
    obtain ⟨c, hc, i, -, rfl⟩ := hbdcov x hx
    exact hne c hc i
  have hex : ∃ k : ℕ, ∃ e : (Fin N × ℕ) × Fin N, H[k]? = some e ∧ π.symm e.2 ∈ Bd := by
    obtain ⟨e, he, hb⟩ := hE
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    by_contra hc
    push Not at hc
    apply hnf
    refine ⟨j, e, hj, ?_, ?_, hnoniso _ hb⟩
    · intro hs
      rcases hUW _ (hseedU _ hs) with hw | hiso
      · exact hWbd _ hw hb
      · obtain ⟨y, hy⟩ := hnoniso _ hb; exact hiso y hy
    · intro old ho heq
      obtain ⟨j', -, hold⟩ := mem_take_idx H j old ho
      exact hc j' old hold (heq ▸ hb)
  let k := Nat.find hex
  obtain ⟨ek, hek, hbk⟩ := Nat.find_spec hex
  obtain ⟨c, hc, m, hm, hmx⟩ := hbdcov _ hbk
  refine ⟨c, hc, hnf, k, ek, hek, ⟨m, hm, ?_⟩, ?_⟩
  · rw [← hmx, Equiv.apply_symm_apply]
  · intro j hj e' he' hb'
    exact Nat.find_min hex hj ⟨e', he', hb'⟩

end SignFreeOracle.Separation.BNDMain

open SignFreeOracle.Separation SignFreeOracle.Separation.BNDSim SignFreeOracle.Separation.BNDGraph
  SignFreeOracle.Separation.BNDAvg SignFreeOracle.Separation.BNDCopy SignFreeOracle.Separation.BNDArith
  SignFreeOracle.Separation.BNDMain QAlgorithms.Complexity

theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (U : Set (Fin (2 ^ bits n))) (σ : PartialLabel (2 ^ bits n)),
      U.ncard ≤ 2 ^ Nat.sqrt n → (∀ v, (σ.val v).isSome ↔ v ∈ U) →
    ∀ (q : ℕ) (A : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n))
        (Finset (Fin (2 ^ bits n)))), q < 2 ^ Nat.sqrt n → A.budget q →
      extensionMean σ (fun π => traceProbability A (anyGraphQuery (yesGraph n NB B) π)
        (fixedSeed σ) (fun history => ∃ e ∈ history, π.symm e.1.1 ∈ boundary n NB B U)) ≤
          (2 : ℝ) ^ (-(n : ℝ) * logN n) / 2 := by
  classical
  obtain ⟨n1, h42⟩ := lemma_4_2
  obtain ⟨n2, hhg⟩ := SignFreeOracle.Separation.Tree.hitting_general
  obtain ⟨n3, hac⟩ := SignFreeOracle.Separation.Indist.attached_copies
  obtain ⟨n4, hymd⟩ := SignFreeOracle.Separation.Diag.yes_maxDegree
  refine ⟨max (max n1 n2) (max (max n3 n4) (2 ^ 28)), ?_⟩
  intro n hn hadm NB B hB U σ hU hσ q A hq hA
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n3 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hn4 : n4 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hn28 : 2 ^ 28 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hadm1, hsq, hdepth, hbits⟩ := hadm
  obtain ⟨hTpos, hroot0, W, C, ι, par, hCcard, hUW, hWbd, hWcl, hbdcov, hcopy⟩ :=
    hac n hn3 ⟨hadm1, hsq, hdepth, hbits⟩ NB B hB U
  set Y := yesGraph n NB B with hY
  set Bd := boundary n NB B U with hBd
  set r0 : Fin (selfSimilar n (Nat.sqrt n)).size := ⟨0, hTpos⟩ with hr0
  set mk : Fin (selfSimilar n (Nat.sqrt n)).size → Prop := fun i => i.val ∈ (selfSimilar n (Nat.sqrt n)).marked with hmk
  set X : ℝ := (2 : ℝ) ^ (-2 * (n : ℝ) * logN n) with hX
  have hX0 : 0 ≤ X := by positivity
  have hseedU : ∀ π, Extends σ π → ∀ x ∈ (fixedSeed σ : Set (Fin (2 ^ bits n))), π.symm x ∈ U := by
    intro π hπ x hx
    simp only [fixedSeed, Finset.coe_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨v, hv⟩ := hx
    rw [← hπ v x hv, Equiv.symm_apply_apply]
    exact (hσ v).mp (by simp [hv])

  have hpt : ∀ π, Extends σ π →
      traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
        (fun history => ∃ e ∈ history, π.symm e.1.1 ∈ Bd) ≤
      traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
        (fun history => FreshNonisolated Y π (fixedSeed σ : Set _) history ∨
          ¬ RootedAddresses Y π (fixedSeed σ : Set _) history) +
      ∑ c ∈ C, traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
        (HitC Y mk (ι c) Bd (fixedSeed σ : Set (Fin (2 ^ bits n))) π) := by
    intro π hπ
    unfold traceProbability
    rw [← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : (Finset.univ.filter fun r => ∃ e ∈ (A.tree (fixedSeed σ) r).transcript
        (anyGraphQuery Y π), π.symm e.1.1 ∈ Bd) ⊆
        (Finset.univ.filter fun r => FreshNonisolated Y π (fixedSeed σ : Set _)
          ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π)) ∨
          ¬ RootedAddresses Y π (fixedSeed σ : Set _)
            ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π))) ∪
        C.biUnion (fun c => Finset.univ.filter fun r =>
          HitC Y mk (ι c) Bd (fixedSeed σ : Set (Fin (2 ^ bits n))) π
            ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π))) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      by_cases hf : FreshNonisolated Y π (fixedSeed σ : Set _)
          ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π))
      · exact Or.inl (Or.inl hf)
      · right
        exact hit_split Y mk ι C Bd W U _ π _ (hseedU π hπ) hUW hWbd hbdcov
          (fun c hc => (hcopy c hc).2.2.1) hr hf
    have := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Finset.univ.filter fun r => FreshNonisolated Y π (fixedSeed σ : Set _)
          ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π)) ∨
          ¬ RootedAddresses Y π (fixedSeed σ : Set _)
            ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π)))
      (C.biUnion (fun c => Finset.univ.filter fun r =>
          HitC Y mk (ι c) Bd (fixedSeed σ : Set (Fin (2 ^ bits n))) π
            ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π))))
    have h3 := Finset.card_biUnion_le (s := C) (t := fun c => Finset.univ.filter fun r =>
          HitC Y mk (ι c) Bd (fixedSeed σ : Set (Fin (2 ^ bits n))) π
            ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery Y π)))
    have h4 := le_trans this (le_trans h2 (Nat.add_le_add_left h3 _))
    beta_reduce
    norm_cast
    convert h4 using 3 <;> first | rfl | (congr 1)

  have hs1 : 1 ≤ Nat.sqrt n := by
    rw [Nat.one_le_iff_ne_zero]; intro h; rw [h] at hsq; omega
  have hsqrtR : ((Nat.sqrt n : ℕ) : ℝ) = Real.sqrt n := sqrt_cast n hsq
  set r : ℕ := 2 * depth n (Nat.sqrt n) + 3 with hrdef
  have hr : (r : ℝ) = 2 * (10 * (n : ℝ) ^ 2 * logN n) + 3 := by
    rw [hrdef]; push_cast
    rw [hdepth (Nat.sqrt n) hs1 le_rfl, hsqrtR]
    have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    rw [show Real.sqrt n * 10 * n * Real.sqrt n * logN n =
      10 * (Real.sqrt n * Real.sqrt n) * n * logN n by ring, this]
    ring

  have hbitsU : U.ncard ≤ 2 ^ bits n / 2 := by
    have hL1 := L_ge_one n (by omega)
    have hb : Nat.sqrt n + 1 ≤ bits n := by
      have h1 : ((Nat.sqrt n : ℕ) : ℝ) + 1 ≤ (bits n : ℝ) := by
        rw [hbits, hsqrtR]
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have : Real.sqrt n ≤ n := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have hL2 : 1 ≤ (logN n) ^ 2 := by nlinarith
        have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        nlinarith
      exact_mod_cast h1
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc U.ncard * 2 ≤ 2 ^ Nat.sqrt n * 2 := Nat.mul_le_mul_right _ hU
      _ = 2 ^ (Nat.sqrt n + 1) := by ring
      _ ≤ 2 ^ bits n := Nat.pow_le_pow_right (by norm_num) hb
  have ha := h42 n hn1 ⟨hadm1, hsq, hdepth, hbits⟩ NB B hB U σ hbitsU hσ Y (Or.inl rfl) q A hA

  have hcopyb : ∀ c ∈ C, extensionMean σ (fun π => traceProbability A (anyGraphQuery Y π)
      (fixedSeed σ) (HitC Y mk (ι c) Bd (fixedSeed σ : Set (Fin (2 ^ bits n))) π)) ≤ X := by
    intro c hc
    obtain ⟨hinj, hιU, hιne, hnb, hroot, hpar, hWsep⟩ := hcopy c hc
    have hmk0 : ¬ mk r0 := hroot0
    have hnb' : ∀ i, i ≠ r0 → ¬ mk i → ∀ y, ((yesGraph n NB B).Adj (ι c i) y ↔
        ∃ j, (treeGraph (selfSimilar n (Nat.sqrt n))).Adj i j ∧ y = ι c j) := by
      intro i hi hmi y
      exact hnb i (fun h => hi (Fin.ext h)) hmi y
    have hroot' := hroot r0 rfl
    have hWsep' : ∀ x ∈ W, (∀ i, x ≠ ι c i) → ∀ i, Y.Adj x (ι c i) → i = r0 :=
      fun x hx hx' i hi => Fin.ext (hWsep x hx hx' i hi)

    have hD : Dr (treeGraph (selfSimilar n (Nat.sqrt n))) r0 ≤ 2 * n := by
      have h1 : Dr (treeGraph (selfSimilar n (Nat.sqrt n))) r0 ≤ (Finset.univ.filter fun y => Y.Adj (ι c r0) y).card := by
        unfold Dr
        rw [← Finset.card_image_of_injective _ hinj]
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        obtain ⟨j, hj, rfl⟩ := hy
        exact (hroot' (ι c j)).mpr (Or.inr ⟨j, hj, rfl⟩)
      have h2 : (Finset.univ.filter fun y => Y.Adj (ι c r0) y).card ≤ maxDegree Y := by
        have : (Finset.univ.filter fun y => Y.Adj (ι c r0) y).card =
            Nat.card {u // Y.Adj (ι c r0) u} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [this]
        unfold maxDegree
        exact le_ciSup (f := fun v => Nat.card {u // Y.Adj v u}) (Set.finite_range _).bddAbove (ι c r0)
      have h3 : maxDegree Y ≤ 2 * n - Nat.sqrt n := hymd n hn4 ⟨hadm1, hsq, hdepth, hbits⟩ NB B hB
      omega
    refine copy_bound Y (treeGraph (selfSimilar n (Nat.sqrt n))) mk r0 U W Bd (ι c) (par c) hmk0 hinj hιU hιne hnb' hroot'
      hpar hWsep' hUW hWcl σ hσ q A hA X hX0 ?_
    intro A' hb hrl
    have hlt : q + Dr (treeGraph (selfSimilar n (Nat.sqrt n))) r0 < 4 * n * 2 ^ Nat.sqrt n := by
      have : 1 ≤ 2 ^ Nat.sqrt n := Nat.one_le_two_pow
      nlinarith
    exact hhg n hn2 ⟨hadm1, hsq, hdepth, hbits⟩ r0 rfl _ A' hlt hb hrl

  have hK : C.card ≤ n * (2 * r * 2 ^ Nat.sqrt n) := by
    refine le_trans hCcard (Nat.mul_le_mul_left _ ?_)
    set U' : Finset (Fin NB) := Finset.univ.filter
      (fun u => ∃ v ∈ U, baseProjection n NB v = some u) with hU'
    have hcl : seedClosure n NB B U = closure B r (U' : Set (Fin NB)) := by
      unfold seedClosure; congr 1; ext u; simp [hU']
    rw [hcl]
    have hU'card : U'.card ≤ 2 ^ Nat.sqrt n := by
      set Uf : Finset (Fin (2 ^ bits n)) := Finset.univ.filter (· ∈ U) with hUf
      have hUfc : Uf.card = U.ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [hUf]
      have : U'.card ≤ (Uf.image (baseProjection n NB)).card := by
        apply Finset.card_le_card_of_injOn some
        · intro u hu
          simp only [hU', Finset.coe_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨v, hv, hvu⟩ := hu
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hUf, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨v, hv, hvu⟩
        · intro a _ b _ h; exact Option.some.inj h
      exact le_trans this (le_trans Finset.card_image_le (hUfc ▸ hU))
    rcases Nat.eq_zero_or_pos U'.card with h0 | hpos
    · have : U' = ∅ := Finset.card_eq_zero.mp h0
      rw [this, Finset.coe_empty]
      have : closure B r (∅ : Set (Fin NB)) = ∅ := by
        apply Set.eq_empty_of_subset_empty
        intro x hx
        exact Set.mem_iInter₂.mp hx ∅ ⟨le_refl _, fun a b _ ha => absurd ha (Set.notMem_empty a)⟩
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
    · have hg := girth_arith n hn28 hsq r hr U'.card hpos hU'card
      have := (lemma_2_8 B U' r _ hpos (by omega) hg hB.2.2.2.2).2
      have h2 : 2 * r * U'.card ≤ 2 * r * 2 ^ Nat.sqrt n := Nat.mul_le_mul_left _ hU'card
      omega

  calc extensionMean σ (fun π => traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
        (fun history => ∃ e ∈ history, π.symm e.1.1 ∈ Bd))
      ≤ extensionMean σ (fun π => traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
          (fun history => FreshNonisolated Y π (fixedSeed σ : Set _) history ∨
            ¬ RootedAddresses Y π (fixedSeed σ : Set _) history) +
          ∑ c ∈ C, traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
            (HitC Y mk (ι c) Bd (fixedSeed σ : Set (Fin (2 ^ bits n))) π)) :=
        extensionMean_le_of_le σ _ _ hpt
    _ = extensionMean σ (fun π => traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
          (fun history => FreshNonisolated Y π (fixedSeed σ : Set _) history ∨
            ¬ RootedAddresses Y π (fixedSeed σ : Set _) history)) +
          ∑ c ∈ C, extensionMean σ (fun π => traceProbability A (anyGraphQuery Y π) (fixedSeed σ)
            (HitC Y mk (ι c) Bd (fixedSeed σ : Set (Fin (2 ^ bits n))) π)) := by
        rw [extensionMean_add, extensionMean_sum]
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) * logN n) / 2 := by
        apply final_arith n hn28 hsq r hr q hq C.card hK _ _ ha
        calc ∑ c ∈ C, extensionMean σ _ ≤ ∑ c ∈ C, X := Finset.sum_le_sum hcopyb
          _ = C.card * X := by rw [Finset.sum_const, nsmul_eq_mul]
