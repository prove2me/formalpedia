-- Prove2me | solution 1 for BinaryTreeAutomata.Automaton.weightedTotal_eq
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:23:27.266478+00:00
-- url     : https://prove2.me/submissions/523109ee-47d7-42dc-ad10-20340bae1184

import Mathlib
import Definitions.hex_73.hex_a6.Def_BinaryTreeAutomata_WeightedMarkings

namespace BinaryTreeAutomata
namespace Automaton

private theorem sum_fibers {X Q R : Type} [Fintype X] [Fintype Q] [DecidableEq Q] [AddCommMonoid R]
    (key : X → Q) (v : Q → X → R) :
    (∑ q, ∑ x, if key x = q then v q x else 0) = ∑ x, v (key x) x := by
  rw [Finset.sum_comm]
  simp

private theorem merge_fibers {X Y Q R : Type} [Fintype X] [Fintype Y] [Fintype Q]
    [DecidableEq Q] [Semiring R] (kx : X → Q) (ky : Y → Q) (v : X → R) (w : Y → R)
    (op : Q → Q → Q) (q : Q) :
    (∑ i, ∑ j, if op i j = q then
        (∑ x, if kx x = i then v x else 0) * (∑ y, if ky y = j then w y else 0) else 0) =
    ∑ x, ∑ y, if op (kx x) (ky y) = q then v x * w y else 0 := by
  classical
  let f := fun i j x y => if op i j = q then v x * w y else 0
  calc
    _ = ∑ i, ∑ j, ∑ x, if kx x = i then (∑ y, if ky y = j then f i j x y else 0) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases h : op i j = q
      · simp only [h,if_true,Fintype.sum_mul_sum,f]
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : kx x = i
        · simp only [hx,if_true]
          apply Finset.sum_congr rfl; intro y _
          by_cases hy : ky y = j <;> simp [hy]
        · simp [hx]
      · simp [f,h]
    _ = ∑ i, ∑ x, if kx x = i then (∑ j, ∑ y, if ky y = j then f i j x y else 0) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      by_cases h : kx x = i <;> simp [h]
    _ = _ := by
      rw [sum_fibers kx]
      apply Finset.sum_congr rfl; intro x _
      exact sum_fibers ky (fun j y => f (kx x) j x y)

variable {L B R : Type} [Semiring R]

private def fiber (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) (q : A.State) : R :=
  ∑ z : t.Marking, if A.eval (t.marked z) = q then t.markingWeight w z else 0

private lemma map_lookup {Q : Type} [DecidableEq Q] (l : List Q) (q : Q) (hq : q ∈ l)
    (f : Q → R) : ((l.map f)[l.idxOf q]?).getD 0 = f q := by
  rw [List.getElem?_map,List.getElem?_idxOf hq]
  rfl

theorem weightTable_state (A : Automaton (L × Bool) B) (w : L → Bool → R)
    (t : Term L B) (q : A.State) :
    ((A.weightTable w t)[A.states.idxOf q]?).getD 0 = fiber A w t q := by
  letI : Fintype A.State := Fintype.ofList A.states A.complete
  have keys : A.states.toFinset = Finset.univ := by ext x; simp [A.complete x]
  induction t generalizing q with
  | leaf a =>
    rw [weightTable,map_lookup _ _ (A.complete q)]
    change _ = ∑ z : Bool, if A.atLeaf (a,z) = q then w a z else 0
    simp [Fintype.sum_bool,add_comm]
  | node b l r il ir =>
    rw [weightTable,map_lookup _ _ (A.complete q)]
    simp_rw [il,ir]
    rw [keys]
    change _ = ∑ p : l.Marking × r.Marking,
      if A.atNode b (A.eval (l.marked p.1)) (A.eval (r.marked p.2)) = q
        then l.markingWeight w p.1 * r.markingWeight w p.2 else 0
    rw [Fintype.sum_prod_type]
    exact merge_fibers (fun x => A.eval (l.marked x)) (fun y => A.eval (r.marked y))
      (l.markingWeight w) (r.markingWeight w) (A.atNode b) q

/-- The materialized state tables give the semiring sum over all accepted leaf assignments.
Taking all leaf weights equal to one in the naturals counts assignments exactly. -/
theorem certified_weightedTotal_eq (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) :
    A.weightedTotal w t =
      ∑ z : t.Marking, if A.accept (A.eval (t.marked z)) then t.markingWeight w z else 0 := by
  letI : Fintype A.State := Fintype.ofList A.states A.complete
  have keys : A.states.toFinset = Finset.univ := by ext x; simp [A.complete x]
  unfold weightedTotal
  simp_rw [weightTable_state]
  rw [keys]
  let key := fun z : t.Marking => A.eval (t.marked z)
  calc
    _ = ∑ q, ∑ z : t.Marking, if key z = q then
           (if A.accept q then t.markingWeight w z else 0) else 0 := by
      apply Finset.sum_congr rfl; intro q _
      cases h : A.accept q <;> simp [h,fiber,key]
    _ = _ := sum_fibers key _

end Automaton
end BinaryTreeAutomata

open BinaryTreeAutomata.Automaton
open BinaryTreeAutomata
variable {L B R : Type} [Semiring R]

theorem solution (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) :
    A.weightedTotal w t =
      ∑ z : t.Marking, if A.accept (A.eval (t.marked z)) then t.markingWeight w z else 0 := by
  apply BinaryTreeAutomata.Automaton.certified_weightedTotal_eq <;> assumption
