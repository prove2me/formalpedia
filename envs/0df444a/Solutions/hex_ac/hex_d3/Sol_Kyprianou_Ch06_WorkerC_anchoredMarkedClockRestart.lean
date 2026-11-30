-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.anchoredMarkedClockRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:08:37.991875+00:00
-- url     : https://prove2.me/submissions/2acc6cdf-f819-48d5-8413-73181dbe629f

import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card
open Set
open scoped NNReal
set_option autoImplicit false

/-- The anchored marked clock restarted at a contact has exactly the
subsequent marks, preceded by an arbitrary strictly positive base mark. -/
theorem solution (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) (hM : ∀ i, 0 < M i)
    (L : NNReal → NNReal)
    (hL : ∀ t, L t = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i)
    (u b : NNReal) (hb : 0 < b) :
    let D := {r : NNReal | 0 < r ∧ u+r ∈ C}
    let n := (C ∩ Ioc 0 u).ncard
    let V : Nat → NNReal := fun j => if j = 0 then b else M (n+j)
    (∀ j, 0 < V j) ∧ ∀ t : NNReal,
      b + (L (u+t) - L u) =
        ∑ j ∈ Finset.range ((D ∩ Ioc 0 t).ncard+1), V j := by
  classical
  dsimp only
  let D : Set NNReal := {r | 0 < r ∧ u+r ∈ C}
  let n := (C ∩ Ioc 0 u).ncard
  let V : Nat → NNReal := fun j => if j = 0 then b else M (n+j)
  refine ⟨fun j => by by_cases hj : j = 0 <;> simp [V,hj,hb,hM],?_⟩
  intro t
  let k := (D ∩ Ioc 0 t).ncard
  have he : {r : NNReal | 0 < r ∧ r ≤ t ∧ u+r ∈ C} = D ∩ Ioc 0 t := by
    ext r; simp [D,and_assoc,and_left_comm,and_comm]
  have hc := Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity C hfin u t
  rw [he] at hc
  change (C ∩ Ioc 0 (u+t)).ncard = n+k at hc
  rw [hL (u+t),hL u,hc,show n+k+1 = n+1+k by omega,Finset.sum_range_add]
  change b + ((∑ i ∈ Finset.range (n+1), M i) +
      (∑ j ∈ Finset.range k, M (n+1+j)) -
      (∑ i ∈ Finset.range (n+1), M i)) = ∑ j ∈ Finset.range (k+1), V j
  rw [add_tsub_cancel_left]
  rw [Finset.sum_range_succ']
  simp only [V,zero_add,if_pos rfl,Nat.succ_ne_zero,if_false]
  rw [add_comm b]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega
