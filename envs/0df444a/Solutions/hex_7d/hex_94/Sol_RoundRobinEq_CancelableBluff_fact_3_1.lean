-- Prove2me | solution 1 for RoundRobinEq.CancelableBluff.fact_3_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:16.491061+00:00
-- url     : https://prove2.me/submissions/c5816cbc-ed6a-4f36-804d-dcfa18374f9e

import Mathlib
import Definitions.hex_b3.hex_ad.Def_RoundRobinEq_CancelableBluff_Setting

open RoundRobinEq.CancelableBluff

section

variable {n : ℕ} [NeZero n] {M : Type*} [Fintype M] [DecidableEq M]

private lemma alloc_step (σ : Fin n → List M) (t : ℕ) :
    allocBefore σ (t + 1) = (match pick σ t with
      | some g => insert g (allocBefore σ t)
      | none => allocBefore σ t) := by
  rw [allocBefore, pick]
  cases top (σ (agentAt n t)) (Finset.univ \ allocBefore σ t) <;> rfl

private lemma alloc_prefix (σ : Fin n → List M) (t : ℕ) :
    allocBefore σ t = ((List.range t).filterMap (pick σ)).toFinset := by
  induction t with
  | zero => simp [allocBefore]
  | succ t ih =>
    rw [alloc_step, List.range_succ, List.filterMap_append, List.toFinset_append]
    cases h : pick σ t <;> simp [h, ih, Finset.union_singleton]

private lemma replay_top (σ : Fin n → List M) (hall : ∀ i g, g ∈ σ i)
    (t : ℕ) (ht : t < Fintype.card M) :
    top (pickOrder σ) (Finset.univ \ allocBefore σ t) = pick σ t := by
  cases h : pick σ t with
  | none =>
    unfold pick top at h
    exact List.find?_eq_none.mpr fun x _ =>
      List.find?_eq_none.mp h x (hall _ x)
  | some g =>
    have hg : decide (g ∈ Finset.univ \ allocBefore σ t) = true := by
      unfold pick top at h
      exact List.find?_some (p := fun x => decide (x ∈ Finset.univ \ allocBefore σ t)) h
    have skip : top ((List.range t).filterMap (pick σ)) (Finset.univ \ allocBefore σ t) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simp [alloc_prefix, hx]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
    unfold top at skip ⊢
    rw [pickOrder, hk, List.range_add, List.range_succ, List.append_assoc,
      List.singleton_append, List.filterMap_append, List.filterMap_cons, h,
      List.find?_append, skip]
    rw [List.find?_cons, hg]
    rfl

end

theorem solution {n : ℕ} [NeZero n] {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin n → Finset M → ℝ) (σ : Fin n → List M) (hσ : IsStrictTruthful v σ) :
    roundRobin (bluff σ) = roundRobin σ := by
  have next_pick (t : ℕ) (ht : t < Fintype.card M)
      (ha : allocBefore (bluff σ) t = allocBefore σ t) :
      pick (bluff σ) t = pick σ t := by
    rw [pick, ha]
    exact replay_top σ (fun i => (hσ i).1.2) t ht
  have same_alloc (t : ℕ) (ht : t ≤ Fintype.card M) :
      allocBefore (bluff σ) t = allocBefore σ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ha := ih (Nat.le_of_succ_le ht)
      rw [alloc_step, alloc_step, next_pick t ht ha, ha]
  funext i
  unfold roundRobin
  apply Finset.biUnion_congr rfl
  intro t ht
  have lt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  rw [next_pick t lt (same_alloc t lt.le)]
