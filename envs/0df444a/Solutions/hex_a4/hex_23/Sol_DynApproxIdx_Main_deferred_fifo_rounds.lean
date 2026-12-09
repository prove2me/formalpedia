-- Prove2me | solution 1 for DynApproxIdx.Main.deferred_fifo_rounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:20:10.866462+00:00
-- url     : https://prove2.me/submissions/b84e8f1a-d2d7-4af7-8677-f3d3f8e1458b

import Definitions.hex_e3.hex_22.Def_DynApproxIdx_Main_DeferredFIFO

open DynApproxIdx.Main

private theorem loadLength (p : ℕ) (xs : List ℕ) : (appendLetters p xs).length = xs.length := by
  induction xs generalizing p <;> simp [appendLetters, *]

private theorem loadAt (p i : ℕ) (xs : List ℕ) :
    (appendLetters p xs)[i]? = xs[i]?.map (fun x => Op.ins (p+i) x) := by
  induction xs generalizing p i with
  | nil => simp [appendLetters]
  | cons x xs ih =>
    cases i with
    | zero => simp [appendLetters]
    | succ i => simpa [appendLetters,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (p+1) i

private theorem planLength (k : ℕ) (T : List ℕ) : (snapshotScript k T).length = snapshotJobs k T := by
  simp [snapshotScript,snapshotJobs,loadLength]

private theorem planLookup (k : ℕ) (T : List ℕ) (i : ℕ) (hi : i < snapshotJobs k T) :
    (snapshotScript k T)[i]? = some (snapshotJob k T i) := by
  let s := max T.length (2^k)
  let pad := s-T.length
  have hlen : T.length+pad=s := by dsimp [pad,s]; omega
  have ha : (appendLetters 0 (T++List.replicate pad 0)).length = s := by simpa [loadLength] using hlen
  change (appendLetters 0 (T++List.replicate pad 0)++List.replicate pad (.del T.length))[i]? = _
  by_cases hs : i < s
  · rw [List.getElem?_append_left (ha ▸ hs),loadAt]
    by_cases ht : i < T.length
    · simp [snapshotJob,show i < max T.length (2^k) from hs,List.getElem?_append_left ht,List.getElem?_eq_getElem ht]
    · have hp : i-T.length < pad := by omega
      simp [snapshotJob,show i < max T.length (2^k) from hs,List.getElem?_append_right (by omega : T.length ≤ i),
        hp,List.getElem?_eq_none (by omega : T.length ≤ i)]
  · have hi' : i < s+pad := hi
    have hh : i-s < pad := by omega
    rw [List.getElem?_append_right (ha ▸ (by omega : s ≤ i)),ha,List.getElem?_replicate,if_pos hh]
    simp [snapshotJob,show ¬ i < max T.length (2^k) from hs]

private theorem batchSlice (k : ℕ) (T : List ℕ) (i n : ℕ) (h : i+n ≤ snapshotJobs k T) :
    snapshotBatch k T i n = ((snapshotScript k T).drop i).take n := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j<n
  · rw [snapshotBatch,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hj),List.getElem_range,
      List.getElem?_take,if_pos hj,List.getElem?_drop]
    exact (planLookup k T (i+j) (by omega)).symm
  · rw [List.getElem?_eq_none (by simpa [snapshotBatch] using Nat.le_of_not_gt hj),List.getElem?_take,if_neg hj]

private theorem arrivalLength (v : Option Op) : (releasedEdit v).length ≤ 1 := by
  cases v with
  | none => decide
  | some op => cases op <;> simp [releasedEdit]

private theorem roundSplit (k : ℕ) (T : List ℕ) (z : DeferredQueue) (service : ℕ) (arrivals : List Op)
    (hz : z.cursor ≤ snapshotJobs k T) :
    let waiting := (snapshotScript k T).drop z.cursor ++ z.edits ++ arrivals
    let next := z.next (snapshotJobs k T) service arrivals
    waiting.take service = z.issue k T service arrivals ∧
    waiting.drop service = (snapshotScript k T).drop next.cursor ++ next.edits := by
  let prior := (snapshotScript k T).drop z.cursor
  have hp : prior.length = snapshotJobs k T-z.cursor := by simp [prior,planLength]
  let t := z.fromSnapshot (snapshotJobs k T) service
  have ht : t = min service prior.length := by simp [t,DeferredQueue.fromSnapshot,hp]
  have hlen : z.cursor+t ≤ snapshotJobs k T := by dsimp [t,DeferredQueue.fromSnapshot]; omega
  have hbatch := batchSlice k T z.cursor t hlen
  change (prior ++ z.edits ++ arrivals).take service = snapshotBatch k T z.cursor t ++ (z.edits++arrivals).take (service-t) ∧
    (prior ++ z.edits ++ arrivals).drop service = (snapshotScript k T).drop (z.cursor+t) ++ (z.edits++arrivals).drop (service-t)
  rw [List.append_assoc,List.take_append,List.drop_append,hbatch,← List.drop_drop]
  have hn : service-prior.length = service-t := by omega
  rw [hn]
  by_cases hs : service ≤ prior.length
  · rw [show t=service by omega]
    exact ⟨rfl,rfl⟩
  · have htl : t=prior.length := by omega
    change prior.take service ++ _ = prior.take t ++ _ ∧ prior.drop service ++ _ = prior.drop t ++ _
    rw [htl,List.take_of_length_le (by omega : prior.length ≤ service), List.take_length,
      List.drop_eq_nil_of_le (by omega : prior.length ≤ service),List.drop_length]
    exact ⟨rfl,rfl⟩

private theorem invariant (k : ℕ) (σ : List Op) (u cap r : ℕ) :
    let z := deferredQueue k σ u cap r
    let T := textAt σ u
    z.cursor ≤ snapshotJobs k T ∧ z.edits.length ≤ r ∧
    (replayQueues k σ u cap r).2 = (snapshotScript k T).drop z.cursor ++ z.edits := by
  induction r with
  | zero => simp [deferredQueue,replayQueues]
  | succ r ih =>
    let z := deferredQueue k σ u cap r
    let T := textAt σ u
    let quota := phaseService k σ u cap r
    let arr := releasedEdit σ[u+r]?
    obtain ⟨hpos,hcount,hwait⟩ := ih
    change (z.next (snapshotJobs k T) quota arr).cursor ≤ _ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · change z.cursor+min quota (snapshotJobs k T-z.cursor) ≤ snapshotJobs k T
      change z.cursor ≤ snapshotJobs k T at hpos
      omega
    · change ((z.edits++arr).drop _).length ≤ r+1
      have ha : arr.length ≤ 1 := arrivalLength _
      have hz : z.edits.length ≤ r := hcount
      simp only [List.length_drop,List.length_append]
      omega
    · change ((replayQueues k σ u cap r).2++arr).drop quota = _
      rw [hwait]
      exact (roundSplit k T z quota arr hpos).2

theorem solution (k : ℕ) (σ : List Op) (u cap r : ℕ) :
    let T := textAt σ u
    let z := deferredQueue k σ u cap r
    let service := phaseService k σ u cap r
    let arrivals := releasedEdit σ[u+r]?
    let batch := z.issue k T service arrivals
    z.cursor ≤ snapshotJobs k T ∧ z.edits.length ≤ r ∧
    (replayQueues k σ u cap r).2 = (snapshotScript k T).drop z.cursor ++ z.edits ∧
    (replayQueues k σ u cap (r+1)).1 = (replayQueues k σ u cap r).1 ++ batch ∧
    batch.length ≤ service ∧ service ≤ cap := by
  let T := textAt σ u
  let z := deferredQueue k σ u cap r
  let service := phaseService k σ u cap r
  let arrivals := releasedEdit σ[u+r]?
  obtain ⟨hp,he,hw⟩ := invariant k σ u cap r
  refine ⟨hp,he,hw,?_,?_,?_⟩
  · change (replayQueues k σ u cap r).1 ++ ((replayQueues k σ u cap r).2++arrivals).take service = _
    rw [hw]
    exact congrArg ((replayQueues k σ u cap r).1 ++ ·) (roundSplit k T z service arrivals hp).1
  · exact (roundSplit k T z service arrivals hp).1 ▸ List.length_take_le _ _
  · unfold phaseService
    split <;> omega
