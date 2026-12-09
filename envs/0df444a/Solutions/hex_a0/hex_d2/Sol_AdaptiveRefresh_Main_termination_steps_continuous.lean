-- Prove2me | solution 1 for AdaptiveRefresh.Main.termination_steps_continuous
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-09T20:03:04.74027+00:00
-- url     : https://prove2.me/submissions/8e5d34a7-ab12-46fa-bec9-5d13a0d61633

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Theorems.hex_a0.hex_3d.Thm_AdaptiveRefresh_Main_refresh_count_continuous

set_option autoImplicit false
open MeasureTheory
open AdaptiveRefresh.Main

private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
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
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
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

private lemma two_le_length_of_samplingContext {n : ℕ} {G : Graph} {η : ℝ}
    (hctx : SamplingContext n G η) : 2 ≤ G.length := by
  have hp_pos : 0 < samplingRate η (initialMaxDegree n G) G.length := hctx.2.2.2.2.2.2.2.1
  have hlog_ne : Real.log G.length ≠ 0 := by
    intro h0
    simp [samplingRate, h0] at hp_pos
  by_contra hm_lt
  have hm_le1 : G.length ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with h0 | h1
  · simp [h0] at hlog_ne
  · simp [h1] at hlog_ne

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

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 10) ≤ continuousTapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true} := by
  have hrc := refresh_count_continuous n G η (min t G.length) hctx S hS
  have hm2 : 2 ≤ G.length := two_le_length_of_samplingContext hctx
  refine le_trans hrc (measure_mono ?_)
  intro ω hω
  have hrun := hω (8 * G.length ^ 2)
  have heq := (refreshRun_eq_min_length n G η t S ω (8 * G.length ^ 2)).1
  rw [← heq] at hrun
  have href : (refreshRun n G η t false S ω (8 * G.length ^ 2)).refreshes ≤ 2 * G.length + 2 := by
    have hmin : min t G.length ≤ G.length := min_le_right t G.length
    omega
  by_contra hnot
  have hfalse : (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = false := by
    cases h : (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped <;> simp_all
  have hstep := step_count_bound n G η t S ω (8 * G.length ^ 2) hfalse
  have hmul : (1 + G.length) * (refreshRun n G η t false S ω (8 * G.length ^ 2)).refreshes ≤
      (1 + G.length) * (2 * G.length + 2) := Nat.mul_le_mul_left _ href
  have hlt : G.length + (1 + G.length) * (2 * G.length + 2) < 8 * G.length ^ 2 := by
    nlinarith
  omega
