-- Prove2me | solution 1 for DataValidation.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T20:39:42.218573+00:00
-- url     : https://prove2.me/submissions/49dc4664-ed74-4d0b-8ecd-d660890ea0a1

import Definitions.hex_a0.hex_a9.Def_DataValidation_Obtainable
import Definitions.hex_47.hex_9a.Def_DataValidation_Policy

set_option autoImplicit false

open DataValidation DataValidation.Instance

namespace DVLemma8

set_option linter.unusedSectionVars false

variable {I : Instance}

theorem mem_transReduction {V : Type} [DecidableEq V] {E : Finset (V × V)} {e : V × V} :
    e ∈ transReduction E ↔ e ∈ E ∧ ¬ HasPath (E.erase e) e.1 e.2 := by
  classical
  unfold transReduction
  rw [Finset.mem_filter]

/-- The successfully probed edges of a history, in order. -/
def sl (h : I.History) : List I.Edge := (h.filter (·.2)).map (·.1)

theorem successes_eq (h : I.History) : successes h = (sl h).toFinset := rfl

theorem mem_sl_probed (h : I.History) {e : I.Edge} (he : e ∈ sl h) : e ∈ probed h := by
  unfold sl at he
  unfold probed
  rw [List.mem_toFinset]
  rw [List.mem_map] at he ⊢
  obtain ⟨x, hx, rfl⟩ := he
  exact ⟨x, (List.mem_filter.1 hx).1, rfl⟩

/-- The invariant for the first half of Lemma 8: the successes, in order, form an obtaining
sequence. -/
def Good (h : I.History) : Prop :=
  (sl h).Nodup ∧ ∀ (i : ℕ) (hi : i < (sl h).length),
    (sl h)[i] ∈ transReduction (I.E \ ((sl h).take i).toFinset)

theorem good_nil : Good ([] : I.History) := by
  refine ⟨by simp [sl], ?_⟩
  intro i hi
  simp [sl] at hi

theorem sl_append_false (h : I.History) (e : I.Edge) : sl (h ++ [(e, false)]) = sl h := by
  simp [sl, List.filter_append]

theorem sl_append_true (h : I.History) (e : I.Edge) : sl (h ++ [(e, true)]) = sl h ++ [e] := by
  simp [sl, List.filter_append]

theorem good_step (π : I.Policy) (ω : I.Outcome) (h : I.History) (hg : Good h)
    (hv : ∀ e, π h = some e → e ∈ probable h) : Good (step π ω h) := by
  unfold step
  cases hπ : π h with
  | none => simpa using hg
  | some e =>
    have hp := hv e hπ
    unfold probable at hp
    rw [Finset.mem_filter] at hp
    obtain ⟨htr, hnp, _⟩ := hp
    by_cases he : e ∈ I.E
    · simp only [he, dite_true]
      cases hω : ω ⟨e, he⟩
      · rw [Good, sl_append_false]; exact hg
      · rw [Good, sl_append_true]
        have henot : e ∉ sl h := fun hm => hnp (mem_sl_probed h hm)
        refine ⟨List.nodup_append.2 ⟨hg.1, List.nodup_singleton e, ?_⟩, ?_⟩
        · intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb; subst hab
          exact henot ha
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hil : i < (sl h).length
          · rw [List.getElem_append_left hil, List.take_append_of_le_length (le_of_lt hil)]
            exact hg.2 i hil
          · have hieq : i = (sl h).length := by omega
            subst hieq
            rw [List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_singleton]
            rw [List.take_append_of_le_length (le_refl _), List.take_length, ← successes_eq]
            exact htr
    · simpa [he] using hg

theorem good_run (π : I.Policy) (hπ : IsValidPolicy π) (ω : I.Outcome) :
    ∀ k, Good (run π ω k) := by
  intro k
  induction k with
  | zero => exact good_nil
  | succ k ih =>
    exact good_step π ω _ ih (fun e he => hπ ω k e he)

/-! ### The converse -/

section Converse

variable (l : List I.Edge)

/-- Follow `l` while every probe succeeds. -/
def follow : I.Policy := fun h => if h.all (·.2) then l[h.length]? else none

theorem follow_some {h : I.History} {e : I.Edge} (he : follow l h = some e) :
    h.all (·.2) = true ∧ ∃ hlt : h.length < l.length, l[h.length] = e := by
  unfold follow at he
  by_cases ha : h.all (·.2) = true
  · rw [if_pos ha] at he
    refine ⟨ha, ?_⟩
    rw [List.getElem?_eq_some_iff] at he
    exact he
  · rw [if_neg ha] at he
    exact absurd he (by simp)

/-- The edges of a run of `follow l` form a prefix of `l`. -/
theorem follow_prefix (hlE : ∀ e ∈ l, e ∈ I.E) (ω : I.Outcome) :
    ∀ k, (run (follow l) ω k).map Prod.fst = l.take (run (follow l) ω k).length ∧
      (run (follow l) ω k).length ≤ l.length := by
  intro k
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [run]
    unfold step
    cases hπ : follow l (run (follow l) ω k) with
    | none => exact ih
    | some e =>
      obtain ⟨_, hlt, hle⟩ := follow_some l hπ
      have heE : e ∈ I.E := hlE e (hle ▸ List.getElem_mem hlt)
      simp only [heE, dite_true, List.map_append, List.map_cons, List.map_nil,
        List.length_append, List.length_singleton]
      refine ⟨?_, by omega⟩
      rw [ih.1, ← hle, List.take_concat_get']

end Converse

end DVLemma8

open DVLemma8 in
theorem solution (I : Instance) (hI : I.IsValid) :
    (∀ π : I.Policy, Instance.IsValidPolicy π → ∀ ω : I.Outcome,
      Obtainable I.E (Instance.successes (Instance.finalHistory π ω))) ∧
    (∀ R : Finset I.Edge, Obtainable I.E R → ∑ e ∈ R, I.τ e ≤ I.T → (∀ e ∈ R, 0 < I.p e) →
      ∃ π : I.Policy, Instance.IsValidPolicy π ∧ ∃ ω : I.Outcome,
        0 < Instance.outcomeProb ω ∧ R ⊆ Instance.successes (Instance.finalHistory π ω)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro π hπ ω
    have hg := good_run π hπ ω I.E.card
    exact ⟨sl _, hg.1, (successes_eq _).symm, hg.2⟩
  · intro R ⟨l, hnd, hto, hl⟩ hτ hp
    have hlE : ∀ e ∈ l, e ∈ I.E := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (Finset.mem_sdiff.1 (mem_transReduction.1 (hl i hi)).1).1
    refine ⟨follow l, ?_, ?_⟩
    · -- validity on every outcome
      intro ω k e he
      obtain ⟨hpre, _⟩ := follow_prefix l hlE ω k
      set h := run (follow l) ω k with hh
      obtain ⟨hall, hlt, hle⟩ := follow_some l he
      rw [List.all_eq_true] at hall
      have hfilt : h.filter (·.2) = h := List.filter_eq_self.2 hall
      have hsl : sl h = l.take h.length := by
        unfold sl; rw [hfilt]; exact hpre
      have hprob : probed h = (l.take h.length).toFinset := by
        unfold probed; rw [hpre]
      have hspent : spent h = ((l.take h.length).map I.τ).sum := by
        unfold spent
        rw [← hpre, List.map_map]
        rfl
      unfold probable
      rw [Finset.mem_filter, successes_eq, hsl, hprob, hspent]
      refine ⟨?_, ?_, ?_⟩
      · rw [← hle]; exact hl _ hlt
      · rw [← hle, List.mem_toFinset]
        intro hm
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
        rw [List.getElem_take] at hjeq
        have hjlt : j < h.length := by
          rw [List.length_take] at hj; omega
        have := (hnd.getElem_inj_iff).1 hjeq
        omega
      · have h1 : ((l.take h.length).map I.τ).sum + I.τ e =
            ((l.take (h.length + 1)).map I.τ).sum := by
          rw [← List.take_concat_get' l h.length hlt, hle, List.map_append, List.sum_append]
          simp
        rw [h1]
        calc ((l.take (h.length + 1)).map I.τ).sum ≤ (l.map I.τ).sum :=
              ((List.take_sublist _ l).map I.τ).sum_le_sum (fun _ _ => Nat.zero_le _)
          _ = ∑ e ∈ R, I.τ e := by rw [← hto, List.sum_toFinset _ hnd]
          _ ≤ I.T := hτ
    · -- the outcome on which every edge of positive probability succeeds
      let ω0 : I.Outcome := fun e => decide (0 < I.p e.1)
      refine ⟨ω0, ?_, ?_⟩
      · unfold outcomeProb
        apply Finset.prod_pos
        intro e _
        by_cases hpe : 0 < I.p e.1
        · have : ω0 e = true := by simp [ω0, hpe]
          rw [if_pos this]
          exact_mod_cast hpe
        · have : ω0 e = false := by simp [ω0, hpe]
          rw [if_neg (by simp [this])]
          have : (I.p e.1 : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpe
          linarith
      · have hrun : ∀ k, run (follow l) ω0 k = (l.take k).map (fun e => (e, true)) := by
          intro k
          induction k with
          | zero => simp [run]
          | succ k ih =>
            simp only [run]
            rw [ih]
            unfold step
            have hlen : ((l.take k).map (fun e => (e, true))).length = min k l.length := by
              simp
            have hall : ((l.take k).map (fun e => (e, true))).all (·.2) = true := by
              rw [List.all_eq_true]
              intro x hx
              obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
              rfl
            by_cases hk : k < l.length
            · have hfo : follow l ((l.take k).map (fun e => (e, true))) = some l[k] := by
                unfold follow
                rw [if_pos hall, hlen, min_eq_left (le_of_lt hk)]
                exact List.getElem?_eq_getElem hk
              rw [hfo]
              have heE : l[k] ∈ I.E := hlE _ (List.getElem_mem hk)
              have hR : l[k] ∈ R := by rw [← hto]; exact List.mem_toFinset.2 (List.getElem_mem hk)
              have hω : ω0 ⟨l[k], heE⟩ = true := by simp [ω0, hp _ hR]
              simp only [heE, dite_true, hω]
              rw [← List.take_concat_get' l k hk, List.map_append]
              rfl
            · have hfo : follow l ((l.take k).map (fun e => (e, true))) = none := by
                unfold follow
                rw [if_pos hall, hlen, min_eq_right (not_lt.1 hk)]
                exact List.getElem?_eq_none (le_refl _)
              rw [hfo]
              simp only
              rw [List.take_of_length_le (not_lt.1 hk),
                List.take_of_length_le (by omega)]
        have hcard : l.length ≤ I.E.card := by
          rw [← List.toFinset_card_of_nodup hnd]
          apply Finset.card_le_card
          intro e he
          exact hlE e (List.mem_toFinset.1 he)
        unfold finalHistory
        rw [hrun, List.take_of_length_le hcard, successes_eq]
        intro e he
        rw [← hto] at he
        unfold sl
        simpa [List.filter_map, Function.comp_def] using he
