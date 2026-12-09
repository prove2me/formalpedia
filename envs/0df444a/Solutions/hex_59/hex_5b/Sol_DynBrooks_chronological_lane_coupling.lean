-- Prove2me | solution 1 for DynBrooks.chronological_lane_coupling
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:14:56.471496+00:00
-- url     : https://prove2.me/submissions/79e048fa-7f32-4b19-b777-5dceab6d6679

import Definitions.hex_44.hex_4f.Def_DynBrooks_ChronologicalLaneRequests

open DynBrooks

private theorem wordPrefix {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) (n : ℕ) :
    lanePrefix ask s (List.ofFn fun i : Fin n => ω i) = chronologicalLanes ask s ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    change ((List.ofFn fun i : Fin n => ω i) ++ [ω n]).foldl (laneSupply ask) (.initial s) = _
    rw [List.foldl_append]
    change laneSupply ask (lanePrefix ask s (List.ofFn fun i : Fin n => ω i)) (ω n) = _
    rw [ih]
    rfl

private theorem requestAt {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) (n : ℕ) :
    demandAt (pairedLaneDemand ask s) ω n =
      (ask (chronologicalLanes ask s ω n).state).map fun q => (chronologicalLanes ask s ω n).key q := by
  simp only [demandAt, pairedLaneDemand, wordPrefix]

private theorem seenMono {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (chronologicalLanes ask s ω m).seen k ≤ (chronologicalLanes ask s ω n).seen k := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    apply le_trans ih
    change (chronologicalLanes ask s ω n).seen k ≤ (laneSupply ask (chronologicalLanes ask s ω n) (ω n)).seen k
    unfold laneSupply
    cases hq : ask (chronologicalLanes ask s ω n).state with
    | none => exact le_rfl
    | some q =>
      by_cases hk : k = q.lane
      · subst k
        simp [LaneCursor.feed]
      · simp [LaneCursor.feed, Function.update_of_ne hk]

private theorem stopStays {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) {m n : ℕ} (hmn : m ≤ n) (hstop : ask (chronologicalLanes ask s ω m).state = none) :
    chronologicalLanes ask s ω n = chronologicalLanes ask s ω m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => simp [chronologicalLanes, ih, laneSupply, hstop]

private theorem freshCall {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S) :
    FreshDemand (pairedLaneDemand ask s) := by
  intro ω n a ha m hmn
  rw [requestAt] at ha
  cases hn : ask (chronologicalLanes ask s ω n).state with
  | none => simp [hn] at ha
  | some qn =>
    simp only [hn, Option.map_some, Option.some.injEq] at ha
    subst a
    cases hm : ask (chronologicalLanes ask s ω m).state with
    | none =>
      rw [stopStays ask s ω hmn.le hm, hm] at hn
      contradiction
    | some qm =>
      refine ⟨(chronologicalLanes ask s ω m).key qm, ?_, ?_⟩
      · simp [requestAt, hm]
      · intro sameKey
        obtain ⟨lanes, counts⟩ := Nat.pair_eq_pair.mp sameKey
        have jump : (chronologicalLanes ask s ω (m+1)).seen qm.lane =
            (chronologicalLanes ask s ω m).seen qm.lane + 1 := by
          simp [chronologicalLanes, laneSupply, hm, LaneCursor.feed]
        have bound := seenMono ask s ω qm.lane (Nat.succ_le_of_lt hmn)
        rw [jump] at bound
        rw [← lanes] at counts
        omega

private theorem matchCall {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω v : ℕ → BitVec w) (h : DemandMatches (pairedLaneDemand ask s) ω v) (r : ℕ) :
    chronologicalLanes ask s ω r = virtualLanes ask s v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [chronologicalLanes, virtualLanes, ← ih]
    cases hq : ask (chronologicalLanes ask s ω r).state with
    | none => simp [laneSupply, hq]
    | some q =>
      have hw := h r ((chronologicalLanes ask s ω r).key q) (by simp [requestAt, hq])
      simp [laneSupply, hq, hw]

theorem solution {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S) :
    let g := pairedLaneDemand ask s
    FreshDemand g ∧
    ∀ ω v, DemandMatches g ω v →
      (∀ r, chronologicalLanes ask s ω r = virtualLanes ask s v r) ∧
      (∀ r, demandAt g ω r = none ↔ ask (virtualLanes ask s v r).state = none) := by
  refine ⟨freshCall ask s, ?_⟩
  intro ω v hm
  have run := matchCall ask s ω v hm
  refine ⟨run, fun r => ?_⟩
  rw [requestAt, run r]
  simp
