-- Prove2me | solution 2 for AdaptiveRefresh.Main.amplified_refresh_event
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-10T19:52:39.000212+00:00
-- url     : https://prove2.me/submissions/483fadbc-39b2-4ee3-b301-1ea1c76ef79f

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
import Mathlib
import Theorems.hex_16.hex_0a.Thm_AdaptiveRefresh_Main_amplified_refresh_count_and_termination
import Theorems.hex_d5.hex_8f.Thm_AdaptiveRefresh_Main_budget_adjacency_tail

/- CounterControlCoverCheck -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
local instance : BorelSpace (List ℝ) := ⟨rfl⟩
end AdaptiveRefresh.Main
end
/- CounterControlCoverCheck -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
open MeasureTheory
local instance : BorelSpace (List ℝ) := ⟨rfl⟩
local instance : BorelSpace (List ℕ) := ⟨rfl⟩
instance : MeasurableSpace (Option ℕ) := ⊤
instance : DiscreteMeasurableSpace (Option ℕ) := by
  change @DiscreteMeasurableSpace (Option ℕ) ⊤
  infer_instance
def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none
def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none
/-- Deterministic work chosen before reading the next tape entry. -/
inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)
noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
    (s : RefreshState n) (command : Option ℕ) : CounterControl n :=
  if s.stopped then .idle else
    match s.pending with
    | e :: es => .sample e es
    | [] =>
      match counterChoice Δ false s with
      | some u => .refresh u true none
      | none =>
        match degreeChoice η Δ s with
        | some u => .refresh u false none
        | none =>
          if t ≤ s.deletions then .stop else
            match command with
            | none => .stop
            | some id =>
              match s.live.find? (fun e => e.id = id) with
              | none => .stop
              | some e => if hu : e.u < n then .refresh ⟨e.u, hu⟩ false (some id) else .stop
def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)
def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}
noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
    CounterControl n → RefreshState n
  | .idle => s
  | .stop => {s with stopped := true}
  | .sample e es =>
    let H := if x < p then s.H ++ [{e with weight := p⁻¹}] else s.H
    {s with
      transient := s.transient ++ [e], H := H, pending := es,
      variance := fun v => s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0,
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}
  | .refresh u isCounter none => contract u isCounter false x s
  | .refresh u isCounter (some id) => contract u isCounter false x (counterWithDeletion s id)
theorem refreshStep_applyCounterControl (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    refreshStep n G η t false S ω i s =
      applyCounterControl (samplingRate η (initialMaxDegree n G) G.length) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [refreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [refreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
        counterStrategyInput]
      cases hctr : counterChoice (initialMaxDegree n G) false s with
      | some u => simp [applyCounterControl, hpend]
      | none =>
        cases hdeg : degreeChoice η (initialMaxDegree n G) s with
        | some u => simp [applyCounterControl, hpend]
        | none =>
          by_cases ht : t ≤ s.deletions
          · simp [ht, applyCounterControl, hpend]
          · simp only [ht, ↓reduceIte]
            generalize S
              (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) = response
            rcases response with ⟨cmd, values⟩
            rcases values with _ | ⟨_, _⟩
            · rcases cmd with _ | ⟨tag, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨id, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨_, _⟩
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              simp only [Nat.zero_add, decodeDeleteResponse, List.length_nil, ↓reduceIte, decodeDeleteCommand]
              cases hfind : s.live.find? (fun e => e.id = id) with
              | none => simp [applyCounterControl, hpend]
              | some e =>
                by_cases hu : e.u < n <;>
                  simp [hu, applyCounterControl, counterWithDeletion, counterStrategyInput, hpend, hst]
            · cases cmd <;> simp [decodeDeleteResponse, applyCounterControl, hpend]
  · simp [refreshStep, counterControl, applyCounterControl, hst]
end AdaptiveRefresh.Main
end
/- RefreshTranscriptReplay -/
section
namespace AdaptiveRefresh.Main
/-- The operation at a contraction, recorded without its random draws. A deletion
carries its original edge index, so the alphabet is finite even for arbitrary identities. -/
abbrev RefreshTranscriptOp (n m : ℕ) := Fin m ⊕ (Fin n × Bool)
/-- All pending samples have been executed at a transcript boundary. Each live
edge is tagged with the tape position of its last sample. -/
structure RefreshReplay where
  live : Graph
  tags : List (Edge × ℕ)
  next : ℕ
def RefreshReplay.vertex {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length) : ℕ :=
  match op with
  | .inl k => G[k].u
  | .inr (v, _) => v
end AdaptiveRefresh.Main
end
/- CounterProofHorizon -/
section
namespace AdaptiveRefresh.Main
open RefreshReplay
private lemma length_filter_ne_lt {l : List Edge} {e : Edge} {id : ℕ}
    (hfind : l.find? (fun x => x.id = id) = some e) :
    (l.filter (fun x => x.id ≠ id)).length + 1 ≤ l.length := by
  have he_mem : e ∈ l := List.mem_of_find?_eq_some hfind
  have he_id : e.id = id := by simpa using List.find?_some hfind
  induction l with
  | nil => cases he_mem
  | cons a as ih =>
    simp only [List.mem_cons] at he_mem
    by_cases ha : a.id = id
    · simp only [List.filter_cons, ne_eq, ha, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      have hle := List.length_filter_le (fun x : Edge => decide ¬x.id = id) as
      omega
    · rcases he_mem with rfl | has
      · exact False.elim (ha he_id)
      · have hfind' : as.find? (fun x => x.id = id) = some e := by
          simpa [List.find?_cons, ha] using hfind
        have ih' := ih hfind' has
        simp only [ne_eq] at ih'
        simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons]
        omega
private lemma refreshRun_eq_min_length (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    refreshRun n G η t false S ω i = refreshRun n G η (min t G.length) false S ω i ∧
      (refreshRun n G η t false S ω i).deletions +
        (refreshRun n G η t false S ω i).live.length ≤ G.length ∧
      (refreshRun n G η t false S ω i).live.Sublist G := by
  induction i with
  | zero =>
    simp [refreshRun]
  | succ i ih =>
    rcases ih with ⟨ih_eq, ih_del, ih_live⟩
    dsimp only [refreshRun]
    rw [← ih_eq]
    set s := refreshRun n G η t false S ω i
    dsimp only [refreshStep]
    by_cases hstop : s.stopped = true
    · simp [hstop, ih_del, ih_live]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        simp [ih_del, ih_live]
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only [contract]
          exact ⟨rfl, ih_del, ih_live⟩
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only [contract]
            exact ⟨rfl, ih_del, ih_live⟩
          | none =>
            dsimp only
            by_cases htm_le : t ≤ G.length
            · rw [min_eq_left htm_le]
              split_ifs with ht
              · exact ⟨rfl, ih_del, ih_live⟩
              · refine ⟨rfl, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live
            · have hmt : min t G.length = G.length := min_eq_right (by omega)
              rw [hmt]
              by_cases hm : G.length ≤ s.deletions
              · have hlive_nil : s.live = [] := by
                  apply List.eq_nil_of_length_eq_zero
                  omega
                simp only [hm, ↓reduceIte]
                by_cases ht : t ≤ s.deletions
                · simp [ht, ih_del, ih_live]
                · simp only [ht, ↓reduceIte]
                  cases S _ with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ⟨rfl, ih_del, ih_live⟩
                    | cons a as =>
                      cases a with
                      | zero => exact ⟨rfl, ih_del, ih_live⟩
                      | succ k =>
                        cases k with
                        | succ _ => exact ⟨rfl, ih_del, ih_live⟩
                        | zero =>
                          cases as with
                          | nil => exact ⟨rfl, ih_del, ih_live⟩
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                              | nil =>
                                rw [hlive_nil] at ih_del ih_live
                                simp only [hlive_nil, List.find?_nil]
                                exact ⟨trivial, by simpa using ih_del, ih_live⟩
              · have ht : ¬ t ≤ s.deletions := by omega
                simp only [hm, ht, ↓reduceIte]
                refine ⟨trivial, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live
private lemma step_count_bound (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hnot : (refreshRun n G η t false S ω i).stopped = false) :
    i + (refreshRun n G η t false S ω i).pending.length ≤
      G.length + (1 + G.length) * (refreshRun n G η t false S ω i).refreshes := by
  induction i with
  | zero =>
    simp [refreshRun]
  | succ i ih =>
    have hprev : (refreshRun n G η t false S ω i).stopped = false := by
      by_contra htrue
      have hst : (refreshRun n G η t false S ω i).stopped = true := by
        cases h : (refreshRun n G η t false S ω i).stopped <;> simp_all
      have hnext : (refreshRun n G η t false S ω (i + 1)).stopped = true := by
        dsimp only [refreshRun, refreshStep]
        simp [hst]
      rw [hnext] at hnot
      cases hnot
    have ih' := ih hprev
    have hlive := (refreshRun_eq_min_length n G η t S ω i).2.2
    dsimp only [refreshRun] at hnot ⊢
    set s := refreshRun n G η t false S ω i
    dsimp only [refreshStep] at hnot ⊢
    simp only [hprev, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
    revert hnot
    cases hpend : s.pending with
    | cons e es =>
      intro _
      rw [hpend] at ih'
      simp only [List.length_cons] at ih' ⊢
      omega
    | nil =>
      rw [hpend] at ih'
      simp only [List.length_nil, add_zero] at ih'
      dsimp only
      cases hcc : counterChoice (initialMaxDegree n G) false s with
      | some u =>
        intro _
        dsimp only [contract]
        have hlen : (incident s.live u.val).length ≤ G.length :=
          le_trans (List.length_filter_le _ _) hlive.length_le
        calc
          (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
          _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
          _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
      | none =>
        dsimp only
        cases hdc : degreeChoice η (initialMaxDegree n G) s with
        | some u =>
          intro _
          dsimp only [contract]
          have hlen : (incident s.live u.val).length ≤ G.length :=
            le_trans (List.length_filter_le _ _) hlive.length_le
          calc
            (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
            _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
            _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
        | none =>
          dsimp only
          split_ifs with hdel
          · intro hnot; simp at hnot
          · cases S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
            | mk fst snd =>
              cases fst with
              | nil => intro hnot; simp at hnot
              | cons a as =>
                cases a with
                | zero => intro hnot; simp at hnot
                | succ k =>
                  cases k with
                  | succ _ => intro hnot; simp at hnot
                  | zero =>
                    cases as with
                    | nil => intro hnot; simp at hnot
                    | cons id bs =>
                      cases bs with
                      | cons _ _ => intro hnot; simp at hnot
                      | nil =>
                        cases snd with
                        | cons _ _ => intro hnot; simp at hnot
                        | nil =>
                          simp only
                          cases s.live.find? (fun e => e.id = id) with
                          | none => intro hnot; simp at hnot
                          | some e =>
                            dsimp only
                            split_ifs with hu
                            · intro hnot
                              dsimp only [contract]
                              have hsub : (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length ≤ G.length :=
                                le_trans (List.length_filter_le _ _)
                                  (le_trans (List.length_filter_le _ _) hlive.length_le)
                              calc
                                (i + 1) + (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length
                                  ≤ i + (1 + G.length) := by omega
                                _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
                                _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
                            · intro hnot; simp at hnot
end AdaptiveRefresh.Main
end
/- RefreshDegreeIdentity -/
section
namespace AdaptiveRefresh.Main
theorem pairWeights_sum_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).map Edge.weight).sum := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then e.weight else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv⟩
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then e.weight else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then e.weight else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]
theorem degree_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    degree n L u = ((incident L u.val).map Edge.weight).sum := by
  exact pairWeights_sum_eq_incident_weight n L hL u
end AdaptiveRefresh.Main
end
/- CounterStoppedCoefficientsCheck -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
noncomputable def counterRunControl {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := refreshRun n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))
end AdaptiveRefresh.Main
end
/- AdjacencyProcessRecurrenceCheck -/
section
namespace AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
theorem adjacency_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    adjacency n G = adjacency n H := by
  ext a b
  change (G.map _).sum = (H.map _).sum
  exact (h.map _).sum_eq
theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) :
    match counterControl Δ η t s cmd with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True := by
  by_cases hst : s.stopped = true
  · simp [counterControl, hst]
  · cases hpend : s.pending with
    | cons e es => simp [counterControl, hst, hpend]
    | nil =>
      simp only [counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend]
      cases counterChoice Δ false s with
      | some u => trivial
      | none =>
        dsimp only
        cases degreeChoice η Δ s with
        | some u => trivial
        | none =>
          dsimp only
          by_cases ht : t ≤ s.deletions
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            cases cmd with
            | none => trivial
            | some d =>
              dsimp only
              cases s.live.find? (fun e => e.id = d) with
              | none => trivial
              | some e => by_cases hu : e.u < n <;> simp [hu]
private theorem filter_partition_perm {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter (fun e => !p e)) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    cases h : p e
    · simpa [h] using ih.cons e
    · simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        using (List.perm_middle : (l.filter (fun e => !p e) ++ e :: l.filter p).Perm
          (e :: (l.filter (fun e => !p e) ++ l.filter p))).trans (ih.cons e)
theorem incident_partition_perm (L : Graph) (u : ℕ) :
    (removeIncident L u ++ incident L u).Perm L := by
  have he : (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)) =
      (fun e => !decide (e.u = u ∨ e.v = u)) := by
    funext e
    by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv]
  unfold incident removeIncident
  rw [he]
  exact filter_partition_perm _ _
theorem refreshRun_partition_perm {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    (s.transient ++ s.pending).Perm s.live := by
  induction i with
  | zero => simp [refreshRun]
  | succ i ih =>
    dsimp only at ih ⊢
    let s := refreshRun n G η t false S ω i
    let p := samplingRate η (initialMaxDegree n G) G.length
    let a := counterRunControl (n := n) G η t S i ω
    have hc : refreshRun n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl n G η t S ω i s
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [hc]
    cases ha : a with
    | idle | stop => exact ih
    | sample e es =>
      change (s.transient ++ s.pending).Perm s.live at ih
      rw [ha] at hp
      have he : s.pending = e :: es := hp
      rw [he] at ih
      simpa [applyCounterControl, List.append_assoc] using ih
    | refresh u flag id =>
      cases id <;> exact incident_partition_perm _ _
end AdaptiveRefresh.Main
end
/- RemainingReductionsCheck -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
open MeasureTheory
open MeasureTheory
open scoped Matrix.Norms.L2Operator
theorem completed_degree_error {n : ℕ} (s : RefreshState n) (η Δ : ℝ)
    (hs : Completed η Δ false s) (v : Fin n) :
    |degree n s.H v - degree n s.live v| ≤ η * Δ / 2 := by
  classical
  by_contra! hv
  have hf : ((List.finRange n).filter
      (fun u => η * Δ / 2 < |degree n s.H u - degree n s.live u|)) = [] := by
    exact List.head?_eq_none_iff.mp hs.2.2
  have hmem : v ∈ (List.finRange n).filter
      (fun u => η * Δ / 2 < |degree n s.H u - degree n s.live u|) :=
    List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
  simp [hf] at hmem
theorem completed_laplacian_of_adjacency {n : ℕ} (s : RefreshState n) (η Δ : ℝ)
    (hbound : 0 ≤ η * Δ / 2) (hs : Completed η Δ false s)
    (htransient : adjacency n s.transient = adjacency n s.live)
    (hadj : opNorm (adjacencyError s) ≤ η * Δ / 2) :
    opNorm (laplacian n s.H - laplacian n s.live) ≤ η * Δ := by
  let A := Matrix.diagonal (fun v => degree n s.H v - degree n s.live v)
  have hA : ‖A‖ ≤ η * Δ / 2 := by
    dsimp [A]
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hbound).mpr fun v => by
      rw [Real.norm_eq_abs]
      exact completed_degree_error s η Δ hs v
  have he : laplacian n s.H - laplacian n s.live = A - adjacencyError s := by
    unfold adjacencyError
    rw [htransient]
    ext u v
    simp only [laplacian, SpectralSparsify.Sampling.lapMat, Matrix.sub_apply,
      SpectralSparsify.Sampling.degMat, A, degree, adjacency]
    by_cases huv : u = v <;> simp [Matrix.diagonal_apply, huv] <;> ring
  rw [he]
  change ‖A - adjacencyError s‖ ≤ η * Δ
  calc
    _ ≤ ‖A‖ + ‖adjacencyError s‖ := norm_sub_le _ _
    _ ≤ η * Δ / 2 + η * Δ / 2 := add_le_add hA hadj
    _ = _ := by ring
end AdaptiveRefresh.Main
end
/- BudgetAnalysisDeterministic -/
section
namespace BudgetAnalysis
open scoped Matrix.Norms.L2Operator
open MeasureTheory AdaptiveRefresh.Main
set_option autoImplicit false
private lemma length_filter_ne_lt {l : List Edge} {e : Edge} {id : ℕ}
    (hfind : l.find? (fun x => x.id = id) = some e) :
    (l.filter (fun x => x.id ≠ id)).length + 1 ≤ l.length := by
  have he_mem : e ∈ l := List.mem_of_find?_eq_some hfind
  have he_id : e.id = id := by simpa using List.find?_some hfind
  induction l with
  | nil => cases he_mem
  | cons a as ih =>
    simp only [List.mem_cons] at he_mem
    by_cases ha : a.id = id
    · simp only [List.filter_cons, ne_eq, ha, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      have hle := List.length_filter_le (fun x : Edge => decide ¬x.id = id) as
      omega
    · rcases he_mem with rfl | has
      · exact False.elim (ha he_id)
      · have hfind' : as.find? (fun x => x.id = id) = some e := by
          simpa [List.find?_cons, ha] using hfind
        have ih' := ih hfind' has
        simp only [ne_eq] at ih'
        simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons]
        omega
private lemma refreshRun_eq_min_length (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    budgetRefreshRun K m n G η t false S ω i = budgetRefreshRun K m n G η (min t G.length) false S ω i ∧
      (budgetRefreshRun K m n G η t false S ω i).deletions +
        (budgetRefreshRun K m n G η t false S ω i).live.length ≤ G.length ∧
      (budgetRefreshRun K m n G η t false S ω i).live.Sublist G := by
  induction i with
  | zero =>
    simp [budgetRefreshRun]
  | succ i ih =>
    rcases ih with ⟨ih_eq, ih_del, ih_live⟩
    dsimp only [budgetRefreshRun]
    rw [← ih_eq]
    set s := budgetRefreshRun K m n G η t false S ω i
    dsimp only [budgetRefreshStep]
    by_cases hstop : s.stopped = true
    · simp [hstop, ih_del, ih_live]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        simp [ih_del, ih_live]
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only [contract]
          exact ⟨rfl, ih_del, ih_live⟩
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only [contract]
            exact ⟨rfl, ih_del, ih_live⟩
          | none =>
            dsimp only
            by_cases htm_le : t ≤ G.length
            · rw [min_eq_left htm_le]
              split_ifs with ht
              · exact ⟨rfl, ih_del, ih_live⟩
              · refine ⟨rfl, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live
            · have hmt : min t G.length = G.length := min_eq_right (by omega)
              rw [hmt]
              by_cases hm : G.length ≤ s.deletions
              · have hlive_nil : s.live = [] := by
                  apply List.eq_nil_of_length_eq_zero
                  omega
                simp only [hm, ↓reduceIte]
                by_cases ht : t ≤ s.deletions
                · simp [ht, ih_del, ih_live]
                · simp only [ht, ↓reduceIte]
                  cases S _ with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ⟨rfl, ih_del, ih_live⟩
                    | cons a as =>
                      cases a with
                      | zero => exact ⟨rfl, ih_del, ih_live⟩
                      | succ k =>
                        cases k with
                        | succ _ => exact ⟨rfl, ih_del, ih_live⟩
                        | zero =>
                          cases as with
                          | nil => exact ⟨rfl, ih_del, ih_live⟩
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                              | nil =>
                                rw [hlive_nil] at ih_del ih_live
                                simp only [hlive_nil, List.find?_nil]
                                exact ⟨trivial, by simpa using ih_del, ih_live⟩
              · have ht : ¬ t ≤ s.deletions := by omega
                simp only [hm, ht, ↓reduceIte]
                refine ⟨trivial, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live
private lemma step_count_bound (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hnot : (budgetRefreshRun K m n G η t false S ω i).stopped = false) :
    i + (budgetRefreshRun K m n G η t false S ω i).pending.length ≤
      G.length + (1 + G.length) * (budgetRefreshRun K m n G η t false S ω i).refreshes := by
  induction i with
  | zero =>
    simp [budgetRefreshRun]
  | succ i ih =>
    have hprev : (budgetRefreshRun K m n G η t false S ω i).stopped = false := by
      by_contra htrue
      have hst : (budgetRefreshRun K m n G η t false S ω i).stopped = true := by
        cases h : (budgetRefreshRun K m n G η t false S ω i).stopped <;> simp_all
      have hnext : (budgetRefreshRun K m n G η t false S ω (i + 1)).stopped = true := by
        dsimp only [budgetRefreshRun, budgetRefreshStep]
        simp [hst]
      rw [hnext] at hnot
      cases hnot
    have ih' := ih hprev
    have hlive := (refreshRun_eq_min_length K m n G η t S ω i).2.2
    dsimp only [budgetRefreshRun] at hnot ⊢
    set s := budgetRefreshRun K m n G η t false S ω i
    dsimp only [budgetRefreshStep] at hnot ⊢
    simp only [hprev, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
    revert hnot
    cases hpend : s.pending with
    | cons e es =>
      intro _
      rw [hpend] at ih'
      simp only [List.length_cons] at ih' ⊢
      omega
    | nil =>
      rw [hpend] at ih'
      simp only [List.length_nil, add_zero] at ih'
      dsimp only
      cases hcc : counterChoice (initialMaxDegree n G) false s with
      | some u =>
        intro _
        dsimp only [contract]
        have hlen : (incident s.live u.val).length ≤ G.length :=
          le_trans (List.length_filter_le _ _) hlive.length_le
        calc
          (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
          _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
          _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
      | none =>
        dsimp only
        cases hdc : degreeChoice η (initialMaxDegree n G) s with
        | some u =>
          intro _
          dsimp only [contract]
          have hlen : (incident s.live u.val).length ≤ G.length :=
            le_trans (List.length_filter_le _ _) hlive.length_le
          calc
            (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
            _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
            _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
        | none =>
          dsimp only
          split_ifs with hdel
          · intro hnot; simp at hnot
          · cases S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
            | mk fst snd =>
              cases fst with
              | nil => intro hnot; simp at hnot
              | cons a as =>
                cases a with
                | zero => intro hnot; simp at hnot
                | succ k =>
                  cases k with
                  | succ _ => intro hnot; simp at hnot
                  | zero =>
                    cases as with
                    | nil => intro hnot; simp at hnot
                    | cons id bs =>
                      cases bs with
                      | cons _ _ => intro hnot; simp at hnot
                      | nil =>
                        cases snd with
                        | cons _ _ => intro hnot; simp at hnot
                        | nil =>
                          simp only
                          cases s.live.find? (fun e => e.id = id) with
                          | none => intro hnot; simp at hnot
                          | some e =>
                            dsimp only
                            split_ifs with hu
                            · intro hnot
                              dsimp only [contract]
                              have hsub : (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length ≤ G.length :=
                                le_trans (List.length_filter_le _ _)
                                  (le_trans (List.length_filter_le _ _) hlive.length_le)
                              calc
                                (i + 1) + (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length
                                  ≤ i + (1 + G.length) := by omega
                                _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
                                _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
                            · intro hnot; simp at hnot
def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none
def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none
/-- Deterministic work chosen before reading the next tape entry. -/
inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)
noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
    (s : RefreshState n) (command : Option ℕ) : CounterControl n :=
  if s.stopped then .idle else
    match s.pending with
    | e :: es => .sample e es
    | [] =>
      match counterChoice Δ false s with
      | some u => .refresh u true none
      | none =>
        match degreeChoice η Δ s with
        | some u => .refresh u false none
        | none =>
          if t ≤ s.deletions then .stop else
            match command with
            | none => .stop
            | some id =>
              match s.live.find? (fun e => e.id = id) with
              | none => .stop
              | some e => if hu : e.u < n then .refresh ⟨e.u, hu⟩ false (some id) else .stop
def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)
def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}
noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
    CounterControl n → RefreshState n
  | .idle => s
  | .stop => {s with stopped := true}
  | .sample e es =>
    let H := if x < p then s.H ++ [{e with weight := p⁻¹}] else s.H
    {s with
      transient := s.transient ++ [e], H := H, pending := es,
      variance := fun v => s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0,
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}
  | .refresh u isCounter none => contract u isCounter false x s
  | .refresh u isCounter (some id) => contract u isCounter false x (counterWithDeletion s id)
theorem refreshStep_applyCounterControl (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    budgetRefreshStep K m n G η t false S ω i s =
      applyCounterControl (budgetSamplingRate K m η (initialMaxDegree n G)) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [budgetRefreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [budgetRefreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
        counterStrategyInput]
      cases hctr : counterChoice (initialMaxDegree n G) false s with
      | some u => simp [applyCounterControl, hpend]
      | none =>
        cases hdeg : degreeChoice η (initialMaxDegree n G) s with
        | some u => simp [applyCounterControl, hpend]
        | none =>
          by_cases ht : t ≤ s.deletions
          · simp [ht, applyCounterControl, hpend]
          · simp only [ht, ↓reduceIte]
            generalize S
              (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) = response
            rcases response with ⟨cmd, values⟩
            rcases values with _ | ⟨_, _⟩
            · rcases cmd with _ | ⟨tag, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨id, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨_, _⟩
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              simp only [Nat.zero_add, decodeDeleteResponse, List.length_nil, ↓reduceIte, decodeDeleteCommand]
              cases hfind : s.live.find? (fun e => e.id = id) with
              | none => simp [applyCounterControl, hpend]
              | some e =>
                by_cases hu : e.u < n <;>
                  simp [hu, applyCounterControl, counterWithDeletion, counterStrategyInput, hpend, hst]
            · cases cmd <;> simp [decodeDeleteResponse, applyCounterControl, hpend]
  · simp [budgetRefreshStep, counterControl, applyCounterControl, hst]
noncomputable def counterRunControl (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := budgetRefreshRun K m n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))
theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) :
    match counterControl Δ η t s cmd with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True := by
  by_cases hst : s.stopped = true
  · simp [counterControl, hst]
  · cases hpend : s.pending with
    | cons e es => simp [counterControl, hst, hpend]
    | nil =>
      simp only [counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend]
      cases counterChoice Δ false s with
      | some u => trivial
      | none =>
        dsimp only
        cases degreeChoice η Δ s with
        | some u => trivial
        | none =>
          dsimp only
          by_cases ht : t ≤ s.deletions
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            cases cmd with
            | none => trivial
            | some d =>
              dsimp only
              cases s.live.find? (fun e => e.id = d) with
              | none => trivial
              | some e => by_cases hu : e.u < n <;> simp [hu]
private theorem filter_partition_perm {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter (fun e => !p e)) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    cases h : p e
    · simpa [h] using ih.cons e
    · simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        using (List.perm_middle : (l.filter (fun e => !p e) ++ e :: l.filter p).Perm
          (e :: (l.filter (fun e => !p e) ++ l.filter p))).trans (ih.cons e)
theorem incident_partition_perm (L : Graph) (u : ℕ) :
    (removeIncident L u ++ incident L u).Perm L := by
  have he : (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)) =
      (fun e => !decide (e.u = u ∨ e.v = u)) := by
    funext e
    by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv]
  unfold incident removeIncident
  rw [he]
  exact filter_partition_perm _ _
theorem refreshRun_partition_perm (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    (s.transient ++ s.pending).Perm s.live := by
  induction i with
  | zero => simp [budgetRefreshRun]
  | succ i ih =>
    dsimp only at ih ⊢
    let s := budgetRefreshRun K m n G η t false S ω i
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let a := counterRunControl K m (n := n) G η t S i ω
    have hc : budgetRefreshRun K m n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl K m n G η t S ω i s
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [hc]
    cases ha : a with
    | idle | stop => exact ih
    | sample e es =>
      change (s.transient ++ s.pending).Perm s.live at ih
      rw [ha] at hp
      have he : s.pending = e :: es := hp
      rw [he] at ih
      simpa [applyCounterControl, List.append_assoc] using ih
    | refresh u flag id =>
      cases id <;> exact incident_partition_perm _ _
theorem adjacency_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    adjacency n G = adjacency n H := by
  ext a b
  change (G.map _).sum = (H.map _).sum
  exact (h.map _).sum_eq
end BudgetAnalysis
end
/- BudgetAnalysisDeterministic -/
section
namespace BudgetAnalysis
open scoped Matrix.Norms.L2Operator
open MeasureTheory AdaptiveRefresh.Main
set_option autoImplicit false
open MeasureTheory
theorem completed_degree_error {n : ℕ} (s : RefreshState n) (η Δ : ℝ)
    (hs : Completed η Δ false s) (v : Fin n) :
    |degree n s.H v - degree n s.live v| ≤ η * Δ / 2 := by
  classical
  by_contra! hv
  have hf : ((List.finRange n).filter
      (fun u => η * Δ / 2 < |degree n s.H u - degree n s.live u|)) = [] := by
    exact List.head?_eq_none_iff.mp hs.2.2
  have hmem : v ∈ (List.finRange n).filter
      (fun u => η * Δ / 2 < |degree n s.H u - degree n s.live u|) :=
    List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
  simp [hf] at hmem
theorem completed_laplacian_of_adjacency {n : ℕ} (s : RefreshState n) (η Δ : ℝ)
    (hbound : 0 ≤ η * Δ / 2) (hs : Completed η Δ false s)
    (htransient : adjacency n s.transient = adjacency n s.live)
    (hadj : opNorm (adjacencyError s) ≤ η * Δ / 2) :
    opNorm (laplacian n s.H - laplacian n s.live) ≤ η * Δ := by
  let A := Matrix.diagonal (fun v => degree n s.H v - degree n s.live v)
  have hA : ‖A‖ ≤ η * Δ / 2 := by
    dsimp [A]
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hbound).mpr fun v => by
      rw [Real.norm_eq_abs]
      exact completed_degree_error s η Δ hs v
  have he : laplacian n s.H - laplacian n s.live = A - adjacencyError s := by
    unfold adjacencyError
    rw [htransient]
    ext u v
    simp only [laplacian, SpectralSparsify.Sampling.lapMat, Matrix.sub_apply,
      SpectralSparsify.Sampling.degMat, A, degree, adjacency]
    by_cases huv : u = v <;> simp [Matrix.diagonal_apply, huv] <;> ring
  rw [he]
  change ‖A - adjacencyError s‖ ≤ η * Δ
  calc
    _ ≤ ‖A‖ + ‖adjacencyError s‖ := norm_sub_le _ _
    _ ≤ η * Δ / 2 + η * Δ / 2 := add_le_add hA hadj
    _ = _ := by ring
theorem termination_of_prefix (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ)
    (hr : ∀ i, (budgetRefreshRun K m n G η t false S ω i).refreshes ≤
      2 * (budgetRefreshRun K m n G η t false S ω i).deletions + 3) :
    (budgetRefreshRun K m n G η t false S ω (8 * (G.length+1)^2)).stopped = true := by
  let i := 8 * (G.length+1)^2
  cases he : (budgetRefreshRun K m n G η t false S ω i).stopped with
  | true => rfl
  | false =>
    have hb := step_count_bound K m n G η t S ω i he
    have hd := (refreshRun_eq_min_length K m n G η t S ω i).2.1
    have hr' := hr i
    have hmul := Nat.mul_le_mul_left (1+G.length) (show
      (budgetRefreshRun K m n G η t false S ω i).refreshes ≤ 2*G.length+3 by omega)
    have hlt : G.length + (1+G.length)*(2*G.length+3) < i := by dsimp [i]; nlinarith
    omega
theorem reference_good_of_prefix_and_adjacency (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (hb : 0 ≤ η * initialMaxDegree n G / 2)
    (hr : ∀ i, (budgetRefreshRun K m n G η t false S ω i).refreshes ≤
      2 * (budgetRefreshRun K m n G η t false S ω i).deletions + 3)
    (ha : ∀ i, opNorm (adjacencyError (budgetRefreshRun K m n G η t false S ω i)) ≤
      η * initialMaxDegree n G / 2) :
    ω ∈ budgetReferenceGood K n m t η G S (fun live H =>
      opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G) := by
  refine Or.inr (Or.inr ⟨termination_of_prefix K m n G η t S ω hr, fun i => ⟨hr i, ?_⟩⟩)
  intro hs
  have hp := refreshRun_partition_perm K m (n := n) G η t S ω i
  dsimp only at hp
  rw [hs.1, List.append_nil] at hp
  exact completed_laplacian_of_adjacency _ _ _ hb hs (adjacency_perm n hp) (ha i)
end BudgetAnalysis
end
/- BudgetAdjacencyReduction -/
section
namespace BudgetAdjacency
open MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
theorem delta_pos (n : ℕ) (G : Graph) (hg : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ []) :
    0 < initialMaxDegree n G := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil G hne
  let u : Fin n := ⟨e.u,(hg.2 e he).1⟩
  have hx : e ∈ incident G u := List.mem_filter.mpr ⟨he,by simp [u]⟩
  have hsum (L : Graph) (hL : ∀ f ∈ L, f.weight = 1) :
      (L.map Edge.weight).sum = (L.length : ℝ) := by
    induction L with
    | nil => simp
    | cons f L ih => simp [hL f (by simp), ih (fun v hv => hL v (by simp [hv])),add_comm]
  have hpos : 0 < degree n G u := by
    rw [degree_eq_incident_weight n G (fun f hf => ⟨(hg.2 f hf).1,(hg.2 f hf).2.1,(hg.2 f hf).2.2.1⟩),
      hsum (incident G u.val) (fun f hf => hw f (List.mem_filter.mp hf).1)]
    exact Nat.cast_pos.mpr (List.length_pos_of_mem hx)
  have hf (a : ℝ) (xs : List ℝ) (v : ℝ) (hv : v ∈ xs) : v ≤ xs.foldl max a := by
    induction xs generalizing a with
    | nil => simp at hv
    | cons x xs ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · have hh (a : ℝ) (xs : List ℝ) : a ≤ xs.foldl max a := by
          induction xs generalizing a with
          | nil => rfl
          | cons y ys ih => exact (le_max_left _ _).trans (ih _)
        exact (le_max_right _ _).trans (hh _ _)
      · exact ih _ hv
  exact hpos.trans_le (hf 0 _ _ (List.mem_ofFn.mpr ⟨u,rfl⟩))
end BudgetAdjacency
end
/- BudgetAccuracyIntegration -/
section
open MeasureTheory AdaptiveRefresh.Main BudgetAnalysis
private theorem frozen (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (ω : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j)
    (hs : (budgetRefreshRun K m n G η t false S ω i).stopped = true) :
    budgetRefreshRun K m n G η t false S ω j = budgetRefreshRun K m n G η t false S ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, budgetRefreshRun, ih]
    simp [budgetRefreshStep, hs]
end

section
open MeasureTheory AdaptiveRefresh.Main BudgetAnalysis

theorem solution (h : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c) := by
  classical
  let d := ⌈c⌉₊
  let a := d + 4
  obtain ⟨K,hK,hmat⟩ := AdaptiveRefresh.Main.budget_adjacency_tail h c hc (a^2)
  have hK1 := (le_max_left 1 (a^2)).trans hK
  refine ⟨K,hK1,?_⟩
  intro n m T η G S hη hu hg hm hw hT hS
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let run := budgetRefreshRun K m n G η T false S
  let Q := fun live H => opNorm (laplacian n H - laplacian n live) ≤ η*Δ
  change continuousTapeLaw (budgetReferenceGood K n m T η G S Q)ᶜ ≤ _
  by_cases hex : G.isEmpty = true ∨ p = 1
  · have he : budgetReferenceGood K n m T η G S Q = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      exact hex.elim Or.inl (fun hp => Or.inr (Or.inl hp))
    simp [he]
  have hn : G ≠ [] := fun he => hex (Or.inl (by simp [he]))
  have hd : 0 < Δ := BudgetAdjacency.delta_pos n G hg hw hn
  have hp : p < 1 := lt_of_le_of_ne (min_le_left _ _) (fun he => hex (Or.inr he))
  let N := 8*(G.length+1)^2
  let badA := {ω | ∃ i ≤ N, opNorm (adjacencyError (run ω i)) > η*Δ/2}
  let badR := (budgetReferenceGood K n m T η G S (fun _ _ => True))ᶜ
  have hprobR : continuousTapeLaw badR ≤ ENNReal.ofReal (budgetFailureHalf m c/2) :=
     amplified_refresh_count_and_termination c K ((le_max_right _ _).trans hK)
       n m T η G S hη hu hg hm hw
  have hprobA : continuousTapeLaw badA ≤ ENNReal.ofReal (budgetFailureHalf m c/2) :=
    hmat n m T η G S hη hu hg hm hw hT hS hn hp
  have hcover : (budgetReferenceGood K n m T η G S Q)ᶜ ⊆ badR ∪ badA := by
    intro ω hbad
    by_contra haway
    have hrGood : ω ∈ budgetReferenceGood K n m T η G S (fun _ _ => True) := by
      by_contra hb
      exact haway (Or.inl hb)
    obtain ⟨hstop,hr⟩ := (hrGood.resolve_left (fun hb => hex (Or.inl hb))).resolve_left
      (fun hb => hex (Or.inr hb))
    have hab i (hi : i ≤ N) : opNorm (adjacencyError (run ω i)) ≤ η*Δ/2 :=
      le_of_not_gt (fun hh => haway (Or.inr ⟨i,hi,hh⟩))
    apply hbad
    apply reference_good_of_prefix_and_adjacency K m n G η T S ω (div_nonneg (mul_nonneg hη.le hd.le) (by norm_num)) (fun i => (hr i).1)
    intro i
    rcases le_total i N with hi | hi
    · exact hab i hi
    · have he := frozen K m n G η T S ω N i hi hstop
      rw [he]
      exact hab N le_rfl
  have hpos : 0 ≤ budgetFailureHalf m c / 2 := by exact div_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)) (by norm_num)
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add hprobR hprobA).trans ?_))
  rw [← ENNReal.ofReal_add hpos hpos]
  apply ENNReal.ofReal_le_ofReal
  linarith

end
