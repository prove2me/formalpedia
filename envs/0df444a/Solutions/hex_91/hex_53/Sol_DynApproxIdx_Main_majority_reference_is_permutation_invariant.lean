-- Prove2me | solution 1 for DynApproxIdx.Main.majority_reference_is_permutation_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:07.09316+00:00
-- url     : https://prove2.me/submissions/4ac6a92c-62cc-43f8-817a-77fedb868d15

import Definitions.hex_f7.hex_5d.Def_DynApproxIdx_Main_MajorityReferencePermutation

open DynApproxIdx.Main DynApproxIdx.Main.MajorityReference
open DynApproxIdx.Main.ErrataDivergence (Word)
set_option maxHeartbeats 1500000

private theorem childPerm (c : ℕ) {xs ys : List Word} (perm : xs.Perm ys) : (child c xs).Perm (child c ys) :=
  perm.filterMap _

private theorem disjointChildren (a b : ℕ) (ne : a≠b) (xs : List Word) :
    (child a xs).length+(child b xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x with
    | nil =>
      change (child a xs).length+(child b xs).length ≤ xs.length+1
      omega
    | cons h t =>
      by_cases ac : a=h
      · have bc : b≠h := fun eq=>ne (ac.trans eq.symm)
        simpa [child,ac,bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.succ_le_succ ih
      · by_cases bc : b=h
        · simpa [child,ac,bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.succ_le_succ ih
        · calc
            _ = (child a xs).length+(child b xs).length := by simp [child,ac,bc]
            _ ≤ _ := ih.trans (Nat.le_succ _)

private theorem selected {xs : List Word} {a : ℕ} (picked : choose xs=some a) :
    a∈xs.filterMap List.head? ∧ xs.length < 2*(child a xs).length := by
  exact ⟨List.mem_of_find?_eq_some picked,of_decide_eq_true (List.find?_some (p:=fun c=>decide (xs.length < 2*(child c xs).length)) picked)⟩

private theorem selectedAgainstNone {xs ys : List Word} {a : ℕ} (perm : xs.Perm ys)
    (pick : choose xs=some a) (none : choose ys=none) : False := by
  obtain ⟨contains,big⟩:=selected pick
  have asY : a∈ys.filterMap List.head? := (perm.filterMap List.head?).mem_iff.mp contains
  have length := perm.length_eq
  have weight := (childPerm a perm).length_eq
  have too : ys.length < 2*(child a ys).length := by omega
  have notFound := List.find?_eq_none.mp none a asY
  exact notFound (decide_eq_true too)

private theorem choosePerm {xs ys : List Word} (perm : xs.Perm ys) : choose xs=choose ys := by
  cases hx : choose xs with
  | none =>
    cases hy : choose ys with
    | none => rfl
    | some b => exact False.elim (selectedAgainstNone perm.symm hy hx)
  | some a =>
    cases hy : choose ys with
    | none => exact False.elim (selectedAgainstNone perm hx hy)
    | some b =>
      have first:=(selected hx).2
      have second:=(selected hy).2
      have eq : a=b := by
        by_contra ne
        have scale := disjointChildren a b ne xs
        have w := (childPerm b perm).length_eq
        have n := perm.length_eq
        omega
      exact congrArg some eq

private theorem heightPerm {xs ys : List Word} (perm : xs.Perm ys) : height xs=height ys := by
  induction perm with
  | nil => rfl
  | cons x h ih => simpa [height] using congrArg (max x.length) ih
  | swap x y rest => simp [height,max_left_comm]
  | trans p q hp hq => exact hp.trans hq

private theorem pathPerm (fuel : ℕ) {xs ys : List Word} (perm : xs.Perm ys) : path fuel xs=path fuel ys := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ f ih =>
    rw [path,path,choosePerm perm]
    cases h : choose ys with
    | none => rfl
    | some c =>
      exact congrArg (List.cons c) (ih (childPerm c perm))

theorem solution : MajorityReferencePermutation.Spec := by
  intro xs ys perm
  refine ⟨choosePerm perm,?_⟩
  unfold heavy
  rw [heightPerm perm]
  exact pathPerm _ perm
