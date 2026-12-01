-- Prove2me | solution 1 for CycleSlack.exact_minimum_common_slack
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T20:45:32.134138+00:00
-- url     : https://prove2.me/submissions/6155396d-bed0-4244-b0bb-083cd56e0fa3

import Definitions.hex_44.hex_44.Def_T69S02CycleSlack
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Duplicate
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped BigOperators
namespace CycleSlack

/-- A graph-tagged vertex allows the edge type to retain parallel edge indices. -/
structure WalkVertex {n m : ℕ} (g : Graph n m) where
  val : Fin n
  deriving DecidableEq

instance {n m : ℕ} (g : Graph n m) : Fintype (WalkVertex g) :=
  Fintype.ofEquiv (Fin n)
    { toFun := WalkVertex.mk
      invFun := WalkVertex.val
      left_inv := fun _ => rfl
      right_inv := fun v => by cases v; rfl }

instance {n m : ℕ} (g : Graph n m) : Quiver (WalkVertex g) where
  Hom a b := { e : Fin m // g.source e = a.val ∧ g.target e = b.val }

def adjustedEdgeWeight {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b : WalkVertex g} (e : a ⟶ b) : ℝ :=
  g.threshold e.val - (if g.relaxable e.val then s else 0)

def walkWeight {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b : WalkVertex g} (p : Quiver.Path a b) : ℝ :=
  p.addWeight (adjustedEdgeWeight s)

/-- The nonpositive closed-walk condition uses actual directed edges, including
self-loops and parallel edges, rather than collapsing them to adjacency. -/
def AllClosedWalksNonpositive {n m : ℕ} (g : Graph n m) (s : ℝ) : Prop :=
  ∀ (v : WalkVertex g) (p : Quiver.Path v v), walkWeight s p ≤ 0

end CycleSlack
namespace CycleSlack
open scoped BigOperators

lemma list_sum_eq_fin_sum {R : Type*} [AddCommMonoid R] (l : List R) :
    l.sum = ∑ i : Fin l.length, l.get i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change a + l.sum = ∑ i : Fin (l.length + 1), (a :: l).get i
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, List.get_cons_succ']
    rw [ih]

#print axioms list_sum_eq_fin_sum
lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β]
    (f : α → β) (l : List α) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change f a + (l.map f).sum =
      ∑ i : Fin (l.length + 1), f ((a :: l).get i)
    rw [Fin.sum_univ_succ]
    simp only [Fin.zero_eta, List.get_cons_zero, List.get_cons_succ']
    rw [ih]

#print axioms list_map_sum_eq_fin_sum
lemma walkWeight_comp {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b c : WalkVertex g} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    walkWeight s (p.comp q) = walkWeight s p + walkWeight s q := by
  simp [walkWeight]

#print axioms walkWeight_comp

def pathEdgeData {V : Type*} [Quiver V] {a b : V} :
    Quiver.Path a b → List (Σ x : V, Σ y : V, x ⟶ y)
  | .nil => []
  | .cons p e => pathEdgeData p ++ [⟨_, ⟨_, e⟩⟩]

lemma pathEdgeData_source_map {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) :
    (pathEdgeData p).map (fun d => d.1) = p.toList.reverse := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    simp [pathEdgeData, Quiver.Path.toList, ih]

lemma pathEdgeData_length {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) : (pathEdgeData p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    simp [pathEdgeData, ih, Quiver.Path.length_cons]

lemma pathEdgeData_target_map {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hp : 0 < p.length) :
    (pathEdgeData p).map (fun d => d.2.1) = (p.toList.reverse).tail ++ [b] := by
  induction p with
  | nil => simp at hp
  | @cons c d p e ih =>
    cases p with
    | nil => simp [pathEdgeData, Quiver.Path.toList]
    | @cons b c p e' =>
      have hih := ih (by simp)
      have hne : (Quiver.Path.cons p e').toList.reverse ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [Quiver.Path.toList] at this
      cases hv : (Quiver.Path.cons p e').toList.reverse with
      | nil => exact (hne hv).elim
      | cons v vs =>
        rw [pathEdgeData]
        simp only [List.map_append, List.map_singleton]
        rw [hih]
        have hsrc : p.toList.reverse ++ [b] = v :: vs := by
          simpa [Quiver.Path.toList, List.reverse_cons] using hv
        rw [hv]
        simp only [Quiver.Path.toList, List.reverse_cons]
        rw [hsrc]
        simp [List.append_assoc]

lemma path_toList_length {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) : p.toList.length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Quiver.Path.toList, ih, Quiver.Path.length_cons]


def pathArrowAt {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b)
    (i : Fin p.length) : Σ x : V, Σ y : V, x ⟶ y :=
  (pathEdgeData p).get ⟨i.val, by simpa [pathEdgeData_length] using i.isLt⟩
def pathVertexAt {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b)
    (i : Fin p.length) : V := (pathArrowAt p i).1

lemma pathVertexAt_eq_arrow_source {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (i : Fin p.length) :
    pathVertexAt p i = (pathArrowAt p i).1 := by
  rfl
#print axioms pathVertexAt_eq_arrow_source

lemma pathVertexAt_injective_of_nodup {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hnd : p.toList.Nodup) :
    Function.Injective (pathVertexAt p) := by
  have hsource : ((pathEdgeData p).map (fun d => d.1)).Nodup := by
    rw [pathEdgeData_source_map]
    exact (List.nodup_reverse).2 hnd
  have hinj := (List.nodup_iff_injective_get.mp hsource)
  intro i j hij
  have hget :
      ((pathEdgeData p).map (fun d => d.1)).get
        ⟨i.val, by simpa [pathEdgeData_length] using i.isLt⟩ =
      ((pathEdgeData p).map (fun d => d.1)).get
        ⟨j.val, by simpa [pathEdgeData_length] using j.isLt⟩ := by
    simpa [pathVertexAt, pathArrowAt] using hij
  have hval := hinj hget
  apply Fin.ext
  simpa using congrArg
    (fun k : Fin ((pathEdgeData p).map (fun d => d.1)).length => k.val) hval

#print axioms pathVertexAt_injective_of_nodup
lemma walkWeight_eq_pathEdgeData_sum {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b : WalkVertex g} (p : Quiver.Path a b) :
    walkWeight s p =
      ((pathEdgeData p).map (fun d => adjustedEdgeWeight s d.2.2)).sum := by
  induction p with
  | nil => simp [walkWeight, pathEdgeData]
  | @cons b c p e ih =>
    unfold walkWeight
    rw [Quiver.Path.addWeight_cons, pathEdgeData]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [← ih]
    simp [walkWeight]
#print axioms walkWeight_eq_pathEdgeData_sum
def pathEdgeDataRev {V : Type*} [Quiver V] {a b : V} :
    Quiver.Path a b → List (Σ x : V, Σ y : V, x ⟶ y)
  | .nil => []
  | .cons p e => ⟨_, ⟨_, e⟩⟩ :: pathEdgeDataRev p

lemma pathEdgeDataRev_source_map {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) :
    (pathEdgeDataRev p).map (fun d => d.1) = p.toList := by
  induction p with
  | nil => rfl
  | @cons b c p e ih => simp [pathEdgeDataRev, Quiver.Path.toList, ih]

lemma pathEdgeDataRev_length {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) : (pathEdgeDataRev p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons b c p e ih => simp [pathEdgeDataRev, ih, Quiver.Path.length_cons]

lemma pathEdgeDataRev_target_map {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hp : 0 < p.length) :
    (pathEdgeDataRev p).map (fun d => d.2.1) = b :: p.toList.dropLast := by
  induction p with
  | nil => simp at hp
  | @cons b c p e ih =>
    cases p with
    | nil => simp [pathEdgeDataRev, Quiver.Path.toList]
    | @cons x b p f =>
      have hih := ih (by simp)
      have htail := congrArg List.tail hih
      simpa [pathEdgeDataRev, Quiver.Path.toList] using htail

#print axioms pathEdgeDataRev_target_map
lemma path_toList_getLast_eq_start {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hp : 0 < p.length) :
    p.toList.getLast (by cases p <;> simp_all) = a := by
  induction p with
  | nil => simp at hp
  | @cons b c p e ih =>
    cases p with
    | nil => simp [Quiver.Path.toList]
    | @cons x b p f =>
      have hpos : 0 < (Quiver.Path.cons p f).length := by simp
      simpa [Quiver.Path.toList] using ih hpos

#print axioms path_toList_getLast_eq_start

def pathArrowRevAt {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b)
    (i : Fin p.length) : Σ x : V, Σ y : V, x ⟶ y :=
  (pathEdgeDataRev p).get ⟨i.val, by simpa [pathEdgeDataRev_length] using i.isLt⟩

def pathVertexRevAt {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b)
    (i : Fin p.length) : V := (pathArrowRevAt p i).1

lemma pathVertexRevAt_injective_of_nodup {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hnd : p.toList.Nodup) :
    Function.Injective (pathVertexRevAt p) := by
  have hsource : ((pathEdgeDataRev p).map (fun d => d.1)).Nodup := by
    rw [pathEdgeDataRev_source_map]
    exact hnd
  have hinj := List.nodup_iff_injective_get.mp hsource
  intro i j hij
  have hget :
      ((pathEdgeDataRev p).map (fun d => d.1)).get
        ⟨i.val, by simpa [pathEdgeDataRev_length] using i.isLt⟩ =
      ((pathEdgeDataRev p).map (fun d => d.1)).get
        ⟨j.val, by simpa [pathEdgeDataRev_length] using j.isLt⟩ := by
    simpa [pathVertexRevAt, pathArrowRevAt] using hij
  have hval := hinj hget
  apply Fin.ext
  simpa using congrArg
    (fun k : Fin ((pathEdgeDataRev p).map (fun d => d.1)).length => k.val) hval

def pathVertexForward {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b)
    (i : Fin p.length) : V := pathVertexRevAt p i.rev

def pathArrowForward {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b)
    (i : Fin p.length) : Σ x : V, Σ y : V, x ⟶ y := pathArrowRevAt p i.rev

#print axioms pathVertexRevAt_injective_of_nodup
lemma walkWeight_eq_pathEdgeDataRev_sum {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b : WalkVertex g} (p : Quiver.Path a b) :
    walkWeight s p =
      ((pathEdgeDataRev p).map (fun d => adjustedEdgeWeight s d.2.2)).sum := by
  induction p with
  | nil => simp [walkWeight, pathEdgeDataRev]
  | @cons b c p e ih =>
    unfold walkWeight
    rw [Quiver.Path.addWeight_cons, pathEdgeDataRev]
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ac_rfl

#print axioms walkWeight_eq_pathEdgeDataRev_sum
lemma fin_rev_sum {R : Type*} [AddCommMonoid R] {l : ℕ} (f : Fin l → R) :
    (∑ i : Fin l, f (Fin.rev i)) = ∑ i : Fin l, f i := by
  simpa [Fin.revPerm] using (Equiv.sum_comp Fin.revPerm f)

#print axioms fin_rev_sum
lemma walkWeight_eq_fin_sum_pathArrowRev {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b : WalkVertex g} (p : Quiver.Path a b) :
    walkWeight s p =
      ∑ i : Fin p.length, adjustedEdgeWeight s (pathArrowRevAt p i).2.2 := by
  rw [walkWeight_eq_pathEdgeDataRev_sum]
  let data := pathEdgeDataRev p
  have hlen : data.length = p.length := pathEdgeDataRev_length p
  calc
    (data.map (fun d => adjustedEdgeWeight s d.2.2)).sum =
        ∑ i : Fin data.length, adjustedEdgeWeight s (data.get i).2.2 :=
      list_map_sum_eq_fin_sum (fun d => adjustedEdgeWeight s d.2.2) data
    _ = ∑ i : Fin p.length, adjustedEdgeWeight s (pathArrowRevAt p i).2.2 := by
      change
        (∑ i : Fin data.length, adjustedEdgeWeight s (data.get i).2.2) =
          ∑ i : Fin p.length,
            adjustedEdgeWeight s (data.get (i.cast hlen.symm)).2.2
      exact (Equiv.sum_comp (finCongr hlen.symm)
        (fun i : Fin data.length =>
          adjustedEdgeWeight s (data.get i).2.2)).symm

lemma walkWeight_eq_fin_sum_pathArrowForward {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b : WalkVertex g} (p : Quiver.Path a b) :
    walkWeight s p =
      ∑ i : Fin p.length, adjustedEdgeWeight s (pathArrowForward p i).2.2 := by
  rw [walkWeight_eq_fin_sum_pathArrowRev]
  simpa [pathArrowForward] using
    (fin_rev_sum (fun i : Fin p.length =>
      adjustedEdgeWeight s (pathArrowRevAt p i).2.2)).symm

#print axioms walkWeight_eq_fin_sum_pathArrowForward
lemma walkWeight_eq_cycleWeight_sub_relaxedCount {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a : WalkVertex g} (p : Quiver.Path a a)
    (c : SimpleCycle g) (hlen : c.length = p.length)
    (hedge : ∀ i : Fin c.length,
      c.edge i = (pathArrowForward p (i.cast hlen)).2.2.val) :
    walkWeight s p = cycleWeight c - s * (relaxedCount c : ℝ) := by
  have hsum :
      (∑ i : Fin p.length, adjustedEdgeWeight s (pathArrowForward p i).2.2) =
        ∑ i : Fin c.length,
          adjustedEdgeWeight s (pathArrowForward p (i.cast hlen)).2.2 := by
    exact (Equiv.sum_comp (finCongr hlen)
      (fun i : Fin p.length =>
        adjustedEdgeWeight s (pathArrowForward p i).2.2)).symm
  have hterm (i : Fin c.length) :
      adjustedEdgeWeight s (pathArrowForward p (i.cast hlen)).2.2 =
        g.threshold (c.edge i) -
          (if g.relaxable (c.edge i) then s else 0) := by
    simp only [adjustedEdgeWeight]
    rw [← hedge i]
  calc
    walkWeight s p =
        ∑ i : Fin p.length, adjustedEdgeWeight s (pathArrowForward p i).2.2 :=
      walkWeight_eq_fin_sum_pathArrowForward s p
    _ = ∑ i : Fin c.length,
          adjustedEdgeWeight s (pathArrowForward p (i.cast hlen)).2.2 := hsum
    _ = ∑ i : Fin c.length,
          (g.threshold (c.edge i) -
            (if g.relaxable (c.edge i) then s else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hterm i
    _ = cycleWeight c - s * (relaxedCount c : ℝ) := by
      rw [Finset.sum_sub_distrib, cycleWeight, relaxedCount]
      congr 1
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp

#print axioms walkWeight_eq_cycleWeight_sub_relaxedCount

lemma path_decompose_of_mem_toList {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) {v : V} (hv : v ∈ p.toList) :
    ∃ q : Quiver.Path a v, ∃ r : Quiver.Path v b,
      p = q.comp r ∧ 0 < r.length := by
  induction p with
  | nil => simp at hv
  | @cons b c p e ih =>
    simp only [Quiver.Path.toList, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨p, e.toPath, by simp [Quiver.Path.comp_toPath_eq_cons], by simp⟩
    · obtain ⟨q, r, hpr, hr⟩ := ih hv
      refine ⟨q, r.cons e, ?_, ?_⟩
      · rw [hpr, Quiver.Path.comp_cons]
      · simp [Quiver.Path.length_cons, hr]


lemma path_split_duplicate_toList {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) {x : V} (hdup : List.Duplicate x p.toList) :
    ∃ q : Quiver.Path a x, ∃ r : Quiver.Path x x, ∃ t : Quiver.Path x b,
      p = q.comp (r.comp t) ∧ 0 < r.length ∧ r.length < p.length := by
  induction p with
  | nil => cases hdup
  | @cons y z p e ih =>
    simp only [Quiver.Path.toList, List.duplicate_cons_iff] at hdup
    rcases hdup with ⟨rfl, hmem⟩ | htail
    · obtain ⟨q, r, hpr, hr⟩ := path_decompose_of_mem_toList p hmem
      refine ⟨q, r, e.toPath, ?_, hr, ?_⟩
      · calc
          p.cons e = (q.comp r).cons e := congrArg (fun u => u.cons e) hpr
          _ = q.comp (r.cons e) := by rw [Quiver.Path.comp_cons]
          _ = q.comp (r.comp e.toPath) := by rw [Quiver.Path.comp_toPath_eq_cons]
      · have hlen := congrArg Quiver.Path.length hpr
        simp only [Quiver.Path.length_comp] at hlen
        simp only [Quiver.Path.length_cons]
        omega
    · obtain ⟨q, r, t, hprt, hr, hrlt⟩ := ih htail
      refine ⟨q, r, t.cons e, ?_, hr, ?_⟩
      · calc
          p.cons e = (q.comp (r.comp t)).cons e := congrArg (fun u => u.cons e) hprt
          _ = q.comp ((r.comp t).cons e) := by rw [Quiver.Path.comp_cons]
          _ = q.comp (r.comp (t.cons e)) := by simp only [← Quiver.Path.comp_cons]
      · simp only [Quiver.Path.length_cons]
        omega

#print axioms path_split_duplicate_toList

lemma closed_path_split_duplicate {V : Type*} [Quiver V] {a : V}
    (p : Quiver.Path a a) {x : V} (hdup : List.Duplicate x p.toList) :
    ∃ q : Quiver.Path a x, ∃ r : Quiver.Path x x, ∃ t : Quiver.Path x a,
      p = q.comp (r.comp t) ∧ 0 < r.length ∧ r.length < p.length ∧
        (q.comp t).length < p.length := by
  obtain ⟨q, r, t, hp, hr, hrlt⟩ := path_split_duplicate_toList p hdup
  refine ⟨q, r, t, hp, hr, hrlt, ?_⟩
  have hlen := congrArg Quiver.Path.length hp
  simp only [Quiver.Path.length_comp] at hlen
  have hsmall : q.length + t.length < p.length := by omega
  simpa only [Quiver.Path.length_comp] using hsmall

#print axioms closed_path_split_duplicate

lemma closed_walk_split_duplicate_weight {n m : ℕ} {g : Graph n m} (s : ℝ)
    {v : WalkVertex g} (p : Quiver.Path v v) {x : WalkVertex g}
    (hdup : List.Duplicate x p.toList) :
    ∃ q : Quiver.Path v x, ∃ r : Quiver.Path x x, ∃ t : Quiver.Path x v,
      p = q.comp (r.comp t) ∧ 0 < r.length ∧ r.length < p.length ∧
      (q.comp t).length < p.length ∧
      walkWeight s p = walkWeight s (q.comp t) + walkWeight s r := by
  obtain ⟨q, r, t, hp, hr, hrlt, hlen⟩ := closed_path_split_duplicate p hdup
  refine ⟨q, r, t, hp, hr, hrlt, hlen, ?_⟩
  rw [hp, walkWeight_comp, walkWeight_comp, walkWeight_comp]
  ac_rfl

#print axioms closed_walk_split_duplicate_weight
#print axioms path_decompose_of_mem_toList

lemma all_closed_walks_nonpositive_of_nodup {n m : ℕ} (g : Graph n m) (s : ℝ)
    (hsimple : ∀ v : WalkVertex g, ∀ p : Quiver.Path v v,
      p.toList.Nodup → walkWeight s p ≤ 0) :
    AllClosedWalksNonpositive g s := by
  intro v p
  have haux : ∀ k, ∀ v : WalkVertex g, ∀ p : Quiver.Path v v,
      p.length = k → walkWeight s p ≤ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v p hp
      by_cases hnd : p.toList.Nodup
      · exact hsimple v p hnd
      · obtain ⟨x, hdup⟩ := (List.exists_duplicate_iff_not_nodup).2 hnd
        obtain ⟨q, r, t, hsplit, hcyclepos, hcyclelen, hrestlen, hweight⟩ :=
          closed_walk_split_duplicate_weight s p hdup
        have hrestlt : (q.comp t).length < k := by
          rw [← hp]
          exact hrestlen
        have hcyclelt : r.length < k := by
          rw [← hp]
          exact hcyclelen
        have hrest : walkWeight s (q.comp t) ≤ 0 :=
          ih (q.comp t).length hrestlt v (q.comp t) rfl
        have hcycle : walkWeight s r ≤ 0 := ih r.length hcyclelt x r rfl
        rw [hweight]
        exact add_nonpos hrest hcycle
  exact haux p.length v p rfl

#print axioms all_closed_walks_nonpositive_of_nodup

/-- The empty closed path has zero adjusted weight. -/
lemma closed_walk_weight_zero_of_length_zero {n m : ℕ} (g : Graph n m) (s : ℝ)
    (v : WalkVertex g) (p : Quiver.Path v v) (hp : p.length = 0) :
    walkWeight s p = 0 := by
  rw [Quiver.Path.eq_nil_of_length_zero p hp]
  simp [walkWeight, Quiver.Path.addWeight]

#print axioms closed_walk_weight_zero_of_length_zero

end CycleSlack
namespace CycleSlack

/-- Reversing a closed path's reverse vertex sequence turns each edge target
into the next cyclic source vertex, including the wraparound edge. -/
theorem reversed_closed_target_index {α : Type*} (xs : List α) (start : α)
    (hp : 0 < xs.length) (hlast : xs.getLast (by cases xs <;> simp_all) = start)
    (i : Fin xs.length) :
    (start :: xs.dropLast).get
        ⟨i.rev.val, by
          simp only [List.length_cons, List.length_dropLast]
          have hi := i.rev.isLt
          omega⟩ =
      xs.get ⟨(nextIndex hp i).rev.val, (nextIndex hp i).rev.isLt⟩ := by
  by_cases hnext : i.val + 1 < xs.length
  · have hmod : (i.val + 1) % xs.length = i.val + 1 := Nat.mod_eq_of_lt hnext
    have hrel : (nextIndex hp i).rev.val + 1 = i.rev.val := by
      simp only [nextIndex, Fin.val_rev, hmod]
      have hi := i.isLt
      omega
    have hvalid : (nextIndex hp i).rev.val < xs.dropLast.length := by
      simp only [List.length_dropLast]
      have hi := i.rev.isLt
      omega
    have hcons := List.getElem_cons_succ start xs.dropLast (nextIndex hp i).rev.val
      (by
        simp only [List.length_cons, List.length_dropLast]
        have hi := i.rev.isLt
        omega)
    have hdrop := List.getElem_dropLast hvalid
    simp only [List.get_eq_getElem]
    simpa only [← hrel] using hcons.trans hdrop
  · have hend : i.val + 1 = xs.length := by have hi := i.isLt; omega
    have hz : i.rev.val = 0 := by simp only [Fin.val_rev]; omega
    have hnext0 : (nextIndex hp i).val = 0 := by
      simp only [nextIndex]
      rw [hend, Nat.mod_self]
    have hlastidx : (nextIndex hp i).rev.val = xs.length - 1 := by
      simp only [Fin.val_rev, hnext0, Nat.zero_add]
    have hne : xs ≠ [] := by intro he; simp [he] at hp
    have hlast' := hlast
    rw [List.getLast_eq_getElem hne] at hlast'
    simp only [List.get_eq_getElem]
    simpa only [hz, hlastidx, List.getElem_cons_zero] using hlast'.symm

#print axioms reversed_closed_target_index
end CycleSlack
namespace CycleSlack

lemma path_toList_length_eq {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) : p.toList.length = p.length := by
  have h := congrArg List.length (pathEdgeDataRev_source_map p)
  simpa [pathEdgeDataRev_length] using h.symm

lemma path_forward_target_eq_next_source {V : Type*} [Quiver V] {a : V}
    (p : Quiver.Path a a) (hp : 0 < p.length) (i : Fin p.length) :
    (pathArrowForward p i).2.1 = pathVertexForward p (nextIndex hp i) := by
  have hlen := path_toList_length_eq p
  let j : Fin p.toList.length := ⟨i.val, by simpa [hlen] using i.isLt⟩
  have hjrev : j.rev.val = i.rev.val := by simp [j, Fin.val_rev, hlen]
  have hjnext : (nextIndex (by simpa [hlen] using hp) j).rev.val =
      (nextIndex hp i).rev.val := by
    simp [j, nextIndex, Fin.val_rev, hlen]
  have hlist := reversed_closed_target_index p.toList a
    (by simpa [hlen] using hp) (path_toList_getLast_eq_start p hp) j
  have htarget := congrArg (fun xs : List V => xs[i.rev.val]?)
    (pathEdgeDataRev_target_map p hp)
  have hsource := congrArg (fun xs : List V => xs[(nextIndex hp i).rev.val]?)
    (pathEdgeDataRev_source_map p)
  simp only [List.getElem?_map] at htarget hsource
  have ht : (pathEdgeDataRev p)[i.rev.val]? = some (pathArrowRevAt p i.rev) := by
    simp [pathArrowRevAt, List.get_eq_getElem, pathEdgeDataRev_length]
  have hs : (pathEdgeDataRev p)[(nextIndex hp i).rev.val]? =
      some (pathArrowRevAt p (nextIndex hp i).rev) := by
    simp [pathArrowRevAt, List.get_eq_getElem, pathEdgeDataRev_length]
  rw [ht] at htarget
  rw [hs] at hsource
  simp only [Option.map_some] at htarget hsource
  have ht' : (a :: p.toList.dropLast)[i.rev.val]? =
      some (pathArrowRevAt p i.rev).2.1 := htarget.symm
  have hs' : p.toList[(nextIndex hp i).rev.val]? =
      some (pathArrowRevAt p (nextIndex hp i).rev).1 := hsource.symm
  have hindex : (a :: p.toList.dropLast)[i.rev.val]? =
      p.toList[(nextIndex hp i).rev.val]? := by
    simp only [List.get_eq_getElem] at hlist
    have hbd1 : i.rev.val < (a :: p.toList.dropLast).length := by
      simp only [List.length_cons, List.length_dropLast, hlen]
      have hi := i.rev.isLt
      omega
    have hbd2 : (nextIndex hp i).rev.val < p.toList.length := by
      simpa [hlen] using (nextIndex hp i).rev.isLt
    rw [List.getElem?_eq_getElem hbd1, List.getElem?_eq_getElem hbd2]
    simpa only [hjrev, hjnext] using congrArg some hlist
  rw [ht', hs'] at hindex
  exact Option.some.inj hindex

noncomputable def simpleCycleOfPath {n m : ℕ} {g : Graph n m}
    {v : WalkVertex g} (p : Quiver.Path v v) (hp : 0 < p.length)
    (hnd : p.toList.Nodup) : SimpleCycle g where
  length := p.length
  positive := hp
  vertex i := (pathVertexForward p i).val
  edge i := (pathArrowForward p i).2.2.val
  source_matches i := (pathArrowForward p i).2.2.property.1
  target_matches i := by
    have h := (pathArrowForward p i).2.2.property.2
    rw [h, path_forward_target_eq_next_source]
  distinct_vertices := by
    intro i j hij
    have hv : pathVertexForward p i = pathVertexForward p j := by
      cases hvi : pathVertexForward p i with
      | mk ai =>
        cases hvj : pathVertexForward p j with
        | mk aj => simp_all
    have hr := pathVertexRevAt_injective_of_nodup p hnd hv
    exact Fin.rev_injective hr

/-- The simple-cycle inequalities imply the closed-walk inequalities once
the edge-preserving cycle has the same adjusted weight. -/
lemma simple_cycles_control_closed_walks {n m : ℕ} (g : Graph n m) (s : ℝ)
    (hweight : ∀ (v : WalkVertex g) (p : Quiver.Path v v)
      (hp : 0 < p.length) (hnd : p.toList.Nodup),
      walkWeight s p = cycleWeight (simpleCycleOfPath p hp hnd) -
        s * (relaxedCount (simpleCycleOfPath p hp hnd) : ℝ))
    (hcycles : ∀ c : SimpleCycle g, cycleWeight c ≤ s * (relaxedCount c : ℝ)) :
    AllClosedWalksNonpositive g s := by
  apply all_closed_walks_nonpositive_of_nodup g s
  intro v p hnd
  by_cases hp : 0 < p.length
  · rw [hweight v p hp hnd]
    exact sub_nonpos.mpr (hcycles (simpleCycleOfPath p hp hnd))
  · have hz : p.length = 0 := Nat.eq_zero_of_not_pos hp
    rw [closed_walk_weight_zero_of_length_zero g s v p hz]


#print axioms path_forward_target_eq_next_source
#print axioms simpleCycleOfPath
end CycleSlack
namespace CycleSlack

/-- If every adjusted edge weight is nonpositive, the zero potential is feasible. -/
lemma feasible_of_adjusted_edge_nonpositive {n m : ℕ} (g : Graph n m) (s : ℝ)
    (h : ∀ e : Fin m, g.threshold e - (if g.relaxable e then s else 0) ≤ 0) :
    Feasible g s := by
  refine ⟨fun _ => 0, ?_⟩
  intro e
  have he := h e
  change (0 : ℝ) ≥ 0 + g.threshold e - (if g.relaxable e then s else 0)
  linarith


/-- A vertex occurring in the backwards vertex list splits a path at that
vertex. -/
lemma exists_factor_of_mem_toList {V : Type*} [Quiver V] {a b v : V}
    (p : Quiver.Path a b) (hv : v ∈ p.toList) :
    ∃ q : Quiver.Path a v, ∃ r : Quiver.Path v b, p = q.comp r := by
  induction p with
  | nil => simp at hv
  | cons p e ih =>
      simp only [Quiver.Path.toList, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨p, e.toPath, rfl⟩
      · obtain ⟨q, r, hr⟩ := ih hv
        refine ⟨q, Quiver.Path.cons r e, ?_⟩
        rw [hr]
        rfl


lemma start_mem_toList {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hp : p.length ≠ 0) : a ∈ p.toList := by
  induction p with
  | nil => simp at hp
  | cons q e ihq =>
      cases q with
      | nil => simp [Quiver.Path.toList]
      | cons r f =>
          simp only [Quiver.Path.toList, List.mem_cons]
          exact Or.inr (by simpa [Quiver.Path.toList] using ihq (by simp))

lemma pathList_length {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b) :
    (b :: p.toList).length = p.length + 1 := by
  induction p <;> simp [Quiver.Path.toList, Quiver.Path.length, *]

lemma path_length_le_card_of_nodup {V : Type*} [Quiver V] [Fintype V]
    {a b : V} (p : Quiver.Path a b) (h : List.Nodup (b :: p.toList)) :
    p.length ≤ Fintype.card V := by
  have hc := List.Nodup.length_le_card h
  rw [pathList_length] at hc
  omega

/-- Erase repeated vertices from a path; nonpositive closed walks ensure that
the resulting path has at least as much weight. -/
lemma loop_erase {V : Type*} [Quiver V] [DecidableEq V]
    (w : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (hclosed : ∀ (v : V) (p : Quiver.Path v v), p.addWeight w ≤ 0)
    {a b : V} (p : Quiver.Path a b) :
    ∃ q : Quiver.Path a b, List.Nodup (b :: q.toList) ∧
      p.addWeight w ≤ q.addWeight w := by
  induction p with
  | nil => exact ⟨.nil, by simp, by simp⟩
  | @cons b c p e ih =>
      obtain ⟨q, hqnd, hqw⟩ := ih
      by_cases hc : c ∈ b :: q.toList
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · refine ⟨q, hqnd, ?_⟩
          have hloop := hclosed c (e.toPath)
          have hloop' : w e ≤ 0 := by
            simpa [Quiver.Hom.toPath, Quiver.Path.addWeight] using hloop
          rw [Quiver.Path.addWeight_cons]
          linarith [hqw, hloop']
        · obtain ⟨q₁, q₂, hqeq⟩ := exists_factor_of_mem_toList q hc
          have hcne : c ≠ b := by
            intro h
            subst c
            exact (List.nodup_cons.mp hqnd).1 hc
          have hcq₂ : c ∈ q₂.toList := by
            apply start_mem_toList
            intro hzero
            have hcb := Quiver.Path.eq_of_length_zero q₂ hzero
            exact hcne hcb
          have hqnd' : List.Nodup (q.toList) := hqnd.of_cons
          have happend : List.Nodup (q₂.toList ++ q₁.toList) := by
            rw [← Quiver.Path.toList_comp q₁ q₂, ← hqeq]
            exact hqnd'
          have hdisj : List.Disjoint q₂.toList q₁.toList :=
            List.disjoint_of_nodup_append happend
          have hcnq₁ : c ∉ q₁.toList := by
            intro hmem
            exact (List.disjoint_left.mp hdisj) hcq₂ hmem
          have hq₁nd : List.Nodup q₁.toList := List.Nodup.of_append_right happend
          refine ⟨q₁, ?_, ?_⟩
          · simpa [List.nodup_cons, hcnq₁] using hq₁nd
          · have hcycle := hclosed c (q₂.cons e)
            have hcycle' : q₂.addWeight w + w e ≤ 0 := by
              simpa [Quiver.Path.addWeight] using hcycle
            rw [Quiver.Path.addWeight_cons]
            calc
              p.addWeight w + w e ≤ q.addWeight w + w e := add_le_add_left hqw (w e)
              _ = q₁.addWeight w + q₂.addWeight w + w e := by rw [hqeq, Quiver.Path.addWeight_comp]
              _ ≤ q₁.addWeight w := by linarith
      · refine ⟨q.cons e, ?_, ?_⟩
        · simpa [Quiver.Path.toList, List.nodup_cons, hc] using hqnd
        · rw [Quiver.Path.addWeight_cons]
          simp only [Quiver.Path.addWeight_cons]
          linarith [hqw]
open scoped BigOperators

noncomputable def edgeWeightBound {n m : ℕ} (g : Graph n m) (s : ℝ) : ℝ :=
  ∑ e : Fin m, |g.threshold e - (if g.relaxable e then s else 0)|

lemma edgeWeightBound_nonneg {n m : ℕ} (g : Graph n m) (s : ℝ) :
    0 ≤ edgeWeightBound g s := by
  apply Finset.sum_nonneg
  intro e he
  exact abs_nonneg _

lemma adjustedEdgeWeight_le_bound {n m : ℕ} (g : Graph n m) (s : ℝ) (e : Fin m) :
    g.threshold e - (if g.relaxable e then s else 0) ≤ edgeWeightBound g s := by
  have hsum : |g.threshold e - (if g.relaxable e then s else 0)| ≤
      edgeWeightBound g s := by
    unfold edgeWeightBound
    exact Finset.single_le_sum
      (fun i hi => abs_nonneg (g.threshold i - (if g.relaxable i then s else 0)))
      (Finset.mem_univ e)
  exact le_trans (le_abs_self _) hsum

lemma walkWeight_le_length_mul_bound {n m : ℕ} {g : Graph n m} (s : ℝ)
    {a b : WalkVertex g} (p : Quiver.Path a b) :
    walkWeight s p ≤ (p.length : ℝ) * edgeWeightBound g s := by
  induction p with
  | nil => simp [walkWeight]
  | cons p e ih =>
      simp only [walkWeight, Quiver.Path.addWeight_cons] at ih ⊢
      have he := adjustedEdgeWeight_le_bound g s e.val
      have hM := edgeWeightBound_nonneg g s
      simp only [Quiver.Path.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        Quiver.Path.addWeight (adjustedEdgeWeight s) p + adjustedEdgeWeight s e ≤
            (p.length : ℝ) * edgeWeightBound g s + edgeWeightBound g s :=
          add_le_add ih he
        _ = (↑p.length + 1) * edgeWeightBound g s := by rw [add_mul, one_mul]

def pathWeightSet {n m : ℕ} (g : Graph n m) (s : ℝ) (v : WalkVertex g) : Set ℝ :=
  {x | ∃ u : WalkVertex g, ∃ p : Quiver.Path u v, walkWeight s p = x}

lemma pathWeightSet_nonempty {n m : ℕ} (g : Graph n m) (s : ℝ)
    (v : WalkVertex g) : (pathWeightSet g s v).Nonempty := by
  refine ⟨0, ?_⟩
  exact ⟨v, Quiver.Path.nil, by simp [pathWeightSet, walkWeight]⟩

lemma pathWeightSet_bddAbove {n m : ℕ} (g : Graph n m) (s : ℝ)
    (h : AllClosedWalksNonpositive g s) (v : WalkVertex g) :
    BddAbove (pathWeightSet g s v) := by
  refine ⟨(n : ℝ) * edgeWeightBound g s, ?_⟩
  rintro x ⟨u, p, rfl⟩
  have hclosed : ∀ (z : WalkVertex g) (q : Quiver.Path z z),
      q.addWeight (adjustedEdgeWeight s) ≤ 0 := by
    intro z q
    exact h z q
  obtain ⟨q, hqnd, hqwt⟩ := loop_erase (adjustedEdgeWeight s) hclosed p
  have hlen := path_length_le_card_of_nodup q hqnd
  have hqbound := walkWeight_le_length_mul_bound s q
  let e : WalkVertex g ≃ Fin n :=
    { toFun := WalkVertex.val
      invFun := WalkVertex.mk
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => rfl }
  have hcard : Fintype.card (WalkVertex g) = n := by
    simpa using (Fintype.card_congr e)
  have hlenNat : q.length ≤ n := by simpa [hcard] using hlen
  have hlen' : (q.length : ℝ) ≤ n := by exact_mod_cast hlenNat
  calc
    walkWeight s p ≤ walkWeight s q := hqwt
    _ ≤ (q.length : ℝ) * edgeWeightBound g s := hqbound
    _ ≤ (n : ℝ) * edgeWeightBound g s :=
      mul_le_mul_of_nonneg_right hlen' (edgeWeightBound_nonneg g s)

noncomputable def pathPotential {n m : ℕ} (g : Graph n m) (s : ℝ)
    (v : WalkVertex g) : ℝ :=
  sSup (pathWeightSet g s v)

theorem nonpositive_closed_walks_has_potential {n m : ℕ} (g : Graph n m) (s : ℝ)
    (h : AllClosedWalksNonpositive g s) : Feasible g s := by
  classical
  letI : Fintype (WalkVertex g) := inferInstance
  refine ⟨fun v => pathPotential g s ⟨v⟩, ?_⟩
  intro e
  let a : WalkVertex g := ⟨g.source e⟩
  let b : WalkVertex g := ⟨g.target e⟩
  let f : a ⟶ b := ⟨e, rfl, rfl⟩
  have hne : (pathWeightSet g s a).Nonempty := pathWeightSet_nonempty g s a
  have hbdd := pathWeightSet_bddAbove g s h a
  have hbdd' := pathWeightSet_bddAbove g s h b
  have hupper : ∀ x ∈ pathWeightSet g s a,
      x ≤ sSup (pathWeightSet g s b) - adjustedEdgeWeight s f := by
    intro x hx
    rcases hx with ⟨u, p, rfl⟩
    have hmem : walkWeight s (p.comp f.toPath) ∈ pathWeightSet g s b := by
      exact ⟨u, p.comp f.toPath, rfl⟩
    have hle := le_csSup hbdd' hmem
    rw [walkWeight_comp] at hle
    have hfwt : walkWeight s f.toPath = adjustedEdgeWeight s f := by
      simp [walkWeight, Quiver.Hom.toPath, Quiver.Path.addWeight]
    rw [hfwt] at hle
    linarith
  have hs := csSup_le hne hupper
  change sSup (pathWeightSet g s a) ≤ _ at hs
  change pathPotential g s b ≥ (pathPotential g s a + g.threshold e) -
    (if g.relaxable e then s else 0)
  have hf : adjustedEdgeWeight s f =
      g.threshold e - (if g.relaxable e then s else 0) := rfl
  unfold pathPotential
  have hfinal : sSup (pathWeightSet g s b) ≥
      sSup (pathWeightSet g s a) + adjustedEdgeWeight s f := by linarith
  rw [hf] at hfinal
  linarith

/-- With no vertices there can be no indexed edges, so feasibility is vacuous. -/
lemma feasible_of_no_vertices {m : ℕ} (g : Graph 0 m) (s : ℝ) : Feasible g s := by
  refine ⟨fun v => Fin.elim0 v, ?_⟩
  intro e
  exact Fin.elim0 (g.source e)

#print axioms feasible_of_adjusted_edge_nonpositive
#print axioms nonpositive_closed_walks_has_potential

end CycleSlack

namespace CycleSlack

/-- A simple cycle has at most one occurrence of each vertex. -/
lemma simple_cycle_length_le {n m : ℕ} {g : Graph n m} (c : SimpleCycle g) :
    c.length ≤ n := by
  simpa using Fintype.card_le_of_injective c.vertex c.distinct_vertices

/-- The finite data of a simple cycle, with its length bounded by the number
of vertices. This retains parallel edges as distinct edge indices. -/
def cycleEncoding {n m : ℕ} {g : Graph n m} (c : SimpleCycle g) :
    Σ l : Fin (n + 1), (Fin l.val → Fin n) × (Fin l.val → Fin m) :=
  ⟨⟨c.length, Nat.lt_succ_of_le (simple_cycle_length_le c)⟩, c.vertex, c.edge⟩

lemma cycleEncoding_injective {n m : ℕ} {g : Graph n m} :
    Function.Injective (cycleEncoding (g := g)) := by
  intro a b h
  cases a with
  | mk al ap av ae asrc atgt ainj =>
    cases b with
    | mk bl bp bv be bsrc btgt binj =>
      have hl : al = bl := by
        have := congrArg (fun z => z.1.val) h
        simpa [cycleEncoding] using this
      subst bl
      have hv : (av, ae) = (bv, be) := by
        apply eq_of_heq
        exact (Sigma.mk.inj_iff.mp h).2
      rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
      rfl

instance simpleCycleFinite {n m : ℕ} {g : Graph n m} : Finite (SimpleCycle g) :=
  Finite.of_injective (cycleEncoding (g := g)) cycleEncoding_injective
/-- A dummy `none` entry contributes zero, so the maximum exists even for
acyclic graphs or graphs with no relaxable cycles. -/
noncomputable def indexedCycleRatio {n m : ℕ} {g : Graph n m} :
    Option (SimpleCycle g) → ℝ
  | none => 0
  | some c => if 0 < relaxedCount c then cycleWeight c / relaxedCount c else 0

noncomputable def minimumSlack {n m : ℕ} (g : Graph n m) : ℝ := by
  classical
  letI : Fintype (SimpleCycle g) := Fintype.ofFinite _
  exact Finset.univ.sup' Finset.univ_nonempty (indexedCycleRatio (g := g))

lemma minimumSlack_nonneg {n m : ℕ} (g : Graph n m) : 0 ≤ minimumSlack g := by
  classical
  letI : Fintype (SimpleCycle g) := Fintype.ofFinite _
  change indexedCycleRatio (g := g) none ≤ _
  exact Finset.le_sup' (indexedCycleRatio (g := g)) (Finset.mem_univ none)

lemma minimumSlack_characterization {n m : ℕ} (g : Graph n m)
    (u : ℝ) (hu : 0 ≤ u) :
    minimumSlack g ≤ u ↔
      ∀ c : SimpleCycle g, 0 < relaxedCount c →
        cycleWeight c ≤ u * (relaxedCount c : ℝ) := by
  classical
  letI : Fintype (SimpleCycle g) := Fintype.ofFinite _
  constructor
  · intro h c hc
    have hc' : (0 : ℝ) < relaxedCount c := Nat.cast_pos.mpr hc
    apply (div_le_iff₀ hc').mp
    have hh : indexedCycleRatio (some c) ≤ minimumSlack g :=
      Finset.le_sup' (indexedCycleRatio (g := g)) (Finset.mem_univ (some c))
    simpa [indexedCycleRatio, hc] using hh.trans h
  · intro h
    apply Finset.sup'_le
    intro opt _
    cases opt with
    | none => exact hu
    | some c =>
      by_cases hc : 0 < relaxedCount c
      · have hc' : (0 : ℝ) < relaxedCount c := Nat.cast_pos.mpr hc
        simpa [indexedCycleRatio, hc] using (div_le_iff₀ hc').mpr (h c hc)
      · simpa [indexedCycleRatio, hc] using hu


lemma nextIndex_eq_rotate {length : ℕ} (positive : 0 < length) (i : Fin length) :
    nextIndex positive i = finRotate length i := by
  have : NeZero length := ⟨Nat.ne_of_gt positive⟩
  rw [finRotate_apply]
  apply Fin.ext
  simp [nextIndex, Fin.val_add]

lemma cycle_weight_bound {n m : ℕ} (g : Graph n m) (s : ℝ)
    (h : Feasible g s) (c : SimpleCycle g) :
    cycleWeight c ≤ s * (relaxedCount c : ℝ) := by
  classical
  obtain ⟨p, hp⟩ := h
  have hsum : (∑ i : Fin c.length, p (c.vertex i)) =
      ∑ i : Fin c.length, p (c.vertex (nextIndex c.positive i)) := by
    simp_rw [nextIndex_eq_rotate]
    exact (Equiv.sum_comp (finRotate c.length) (fun i => p (c.vertex i))).symm
  have hineq : (∑ i : Fin c.length, (p (c.vertex i) + g.threshold (c.edge i) -
      (if g.relaxable (c.edge i) then s else 0))) ≤
      ∑ i : Fin c.length, p (c.vertex (nextIndex c.positive i)) := by
    apply Finset.sum_le_sum
    intro i hi
    simpa [c.source_matches i, c.target_matches i] using hp (c.edge i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hineq
  have hrel : (∑ i : Fin c.length, (if g.relaxable (c.edge i) then s else 0)) =
      s * (relaxedCount c : ℝ) := by
    unfold relaxedCount
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split <;> simp_all
  rw [hrel, ← hsum] at hineq
  dsimp [cycleWeight]
  linarith

lemma hard_positive_cycle_infeasible {n m : ℕ} (g : Graph n m)
    (c : SimpleCycle g) (hc : relaxedCount c = 0) (hw : 0 < cycleWeight c)
    (s : ℝ) : ¬ Feasible g s := by
  intro h
  have hbound := cycle_weight_bound g s h c
  simp [hc] at hbound
  linarith

lemma hard_cycle_obstruction {n m : ℕ} (g : Graph n m) :
    (∃ c : SimpleCycle g, relaxedCount c = 0 ∧ 0 < cycleWeight c) →
      ∀ s : ℝ, 0 ≤ s → ¬ Feasible g s := by
  rintro ⟨c, hc, hw⟩ s _
  exact hard_positive_cycle_infeasible g c hc hw s
/-- Once the converse cycle criterion is proved for this graph, the finite
maximum above gives every part of the stated minimum-slack characterization. -/
lemma minimum_characterization_from_cycle_converse {n m : ℕ} (g : Graph n m)
    (hconv : ∀ s : ℝ, 0 ≤ s →
      (∀ c : SimpleCycle g, cycleWeight c ≤ s * (relaxedCount c : ℝ)) →
        Feasible g s)
    (hhard : ∀ c : SimpleCycle g, relaxedCount c = 0 → cycleWeight c ≤ 0) :
    ∃ minimum : ℝ, 0 ≤ minimum ∧ Feasible g minimum ∧
      (∀ s : ℝ, 0 ≤ s → (Feasible g s ↔ minimum ≤ s)) ∧
      (∀ u : ℝ, 0 ≤ u → (minimum ≤ u ↔
        ∀ c : SimpleCycle g, 0 < relaxedCount c →
          cycleWeight c ≤ u * (relaxedCount c : ℝ))) := by
  have hnonneg : 0 ≤ minimumSlack g := minimumSlack_nonneg g
  have hfeasible : ∀ s : ℝ, 0 ≤ s → minimumSlack g ≤ s → Feasible g s := by
    intro s hs hmin
    apply hconv s hs
    intro c
    by_cases hc : 0 < relaxedCount c
    · exact (minimumSlack_characterization g s hs).mp hmin c hc
    · have hz : relaxedCount c = 0 := Nat.eq_zero_of_not_pos hc
      simpa [hz] using hhard c hz
  refine ⟨minimumSlack g, hnonneg, hfeasible _ hnonneg le_rfl, ?_, ?_⟩
  · intro s hs
    constructor
    · intro h
      apply (minimumSlack_characterization g s hs).mpr
      intro c _
      exact cycle_weight_bound g s h c
    · exact hfeasible s hs
  · intro u hu
    exact minimumSlack_characterization g u hu



#print axioms simple_cycle_length_le
#print axioms cycleEncoding_injective
#print axioms minimumSlack_nonneg
#print axioms minimumSlack_characterization
#print axioms minimum_characterization_from_cycle_converse
#print axioms nextIndex_eq_rotate
#print axioms cycle_weight_bound
#print axioms hard_positive_cycle_infeasible
#print axioms hard_cycle_obstruction

end CycleSlack
namespace CycleSlack

theorem final_from_weight {n m : ℕ} (g : Graph n m)
    (hweight : ∀ (s : ℝ) (v : WalkVertex g) (p : Quiver.Path v v)
      (hp : 0 < p.length) (hnd : p.toList.Nodup),
      walkWeight s p = cycleWeight (simpleCycleOfPath p hp hnd) -
        s * (relaxedCount (simpleCycleOfPath p hp hnd) : ℝ)) :
    ((∃ c : SimpleCycle g, relaxedCount c = 0 ∧ 0 < cycleWeight c) →
      ∀ slack : ℝ, 0 ≤ slack → ¬ Feasible g slack) ∧
    ((∀ c : SimpleCycle g, relaxedCount c = 0 → cycleWeight c ≤ 0) →
      ∃ minimum : ℝ, 0 ≤ minimum ∧ Feasible g minimum ∧
        (∀ slack : ℝ, 0 ≤ slack → (Feasible g slack ↔ minimum ≤ slack)) ∧
        (∀ upper : ℝ, 0 ≤ upper → (minimum ≤ upper ↔
          ∀ c : SimpleCycle g, 0 < relaxedCount c →
            cycleWeight c ≤ upper * (relaxedCount c : ℝ)))) := by
  refine ⟨hard_cycle_obstruction g, ?_⟩
  intro hhard
  apply minimum_characterization_from_cycle_converse g _ hhard
  intro s hs hcycles
  apply nonpositive_closed_walks_has_potential g s
  exact simple_cycles_control_closed_walks g s (hweight s) hcycles

#print axioms final_from_weight
end CycleSlack

theorem solution {n m : ℕ} (g : CycleSlack.Graph n m) :
    ((∃ c : CycleSlack.SimpleCycle g, CycleSlack.relaxedCount c = 0 ∧
        0 < CycleSlack.cycleWeight c) →
      ∀ slack : ℝ, 0 ≤ slack → ¬ CycleSlack.Feasible g slack) ∧
    ((∀ c : CycleSlack.SimpleCycle g, CycleSlack.relaxedCount c = 0 →
        CycleSlack.cycleWeight c ≤ 0) →
      ∃ minimum : ℝ, 0 ≤ minimum ∧ CycleSlack.Feasible g minimum ∧
        (∀ slack : ℝ, 0 ≤ slack → (CycleSlack.Feasible g slack ↔ minimum ≤ slack)) ∧
        (∀ upper : ℝ, 0 ≤ upper → (minimum ≤ upper ↔
          ∀ c : CycleSlack.SimpleCycle g, 0 < CycleSlack.relaxedCount c →
            CycleSlack.cycleWeight c ≤ upper * (CycleSlack.relaxedCount c : ℝ)))) := by
  apply CycleSlack.final_from_weight g
  intro s v p hp hnd
  apply CycleSlack.walkWeight_eq_cycleWeight_sub_relaxedCount s p
    (CycleSlack.simpleCycleOfPath p hp hnd) rfl
  intro i
  rfl
