-- Prove2me | solution 1 for P06ReadDagTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:16:45.685154+00:00
-- url     : https://prove2.me/submissions/be2772b4-29e7-4b6e-ad8e-be360d310280

import Definitions.hex_50.hex_7e.Def_P06ReadDag
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section
namespace P06ReadDag
open MvPolynomial
variable {I T J : Type} {n : ℕ} [DecidableEq I] [DecidableEq T]

private theorem weighted_map (a : P I) (f : List (Step I) → P I) (l : List (List (Step I))) :
    (l.map fun p => a * f p).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih,mul_add]

private theorem expansion (D : Graph I T n) (t : T) (m : List (Step I)) (r : Fin n) :
    fold (route t m) D r = ((fold (paths t) D r).map fun p => (p.map (factor m)).prod).sum := by
  induction D with
  | empty => exact Fin.elim0 r
  | push d g ih =>
    cases r using Fin.cases with
    | succ j => simp only [fold,Fin.cons_succ]; exact ih j
    | zero =>
      simp only [fold,Fin.cons_zero]
      cases g with
      | output u => by_cases ht : t = u <;> simp [paths,route,ht]
      | query i a b =>
        simp only [route,paths,List.map_append,List.sum_append,List.map_map,
          Function.comp_def,List.map_cons,List.prod_cons,weighted_map,← ih]

private theorem mask_weight (m : List (Step I)) (p : List (Step I)) (h : Covers m p) :
    indicator p = indicator m * (p.map (factor m)).prod := by
  obtain ⟨u,hp,hu⟩ := h
  have hm : m.map (factor m) = m.map (fun _ => (1 : P I)) := by
    apply List.map_congr_left
    intro i hi
    simp [factor,hi]
  have he : u.map (factor m) = u.map weight := by
    apply List.map_congr_left
    intro i hi
    simp [factor,hu i hi]
  unfold indicator
  rw [(hp.map weight).prod_eq,(hp.map (factor m)).prod_eq,
      List.map_append,List.map_append,List.prod_append,List.prod_append,he,hm]
  simp

private theorem extract (D : Graph I T n) (t : T) (m : List (Step I)) (r : Fin n)
    (h : ∀ p ∈ fold (paths t) D r, Covers m p) :
    fold (route t []) D r = indicator m * fold (route t m) D r := by
  rw [expansion,expansion,← weighted_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have ef : (factor [] : Step I → P I) = weight := by funext i; simp [factor]
  rw [ef]
  exact mask_weight m p (h p hp)

private theorem factor_deg (m : List (Step I)) (i : Step I) : (factor m i).totalDegree ≤ 1 := by
  unfold factor weight
  split
  · simp
  · split
    · simp
    · exact (totalDegree_add _ _).trans (by simp)

private theorem route_bound (D : Graph I T n) (t : T) (m : List (Step I)) (r : Fin n) :
    (fold (route t m) D r).totalDegree ≤ fold depth D r := by
  induction D with
  | empty => exact Fin.elim0 r
  | push d g ih =>
    cases r using Fin.cases with
    | succ j => simp only [fold,Fin.cons_succ]; exact ih j
    | zero =>
      simp only [fold,Fin.cons_zero]
      cases g with
      | output u => by_cases ht : t = u <;> simp [route,depth,ht]
      | query i a b =>
        simp only [depth,route]
        apply (totalDegree_add _ _).trans
        rw [add_comm _ 1]
        exact max_le ((totalDegree_mul _ _).trans (Nat.add_le_add (factor_deg _ _)
          ((ih a).trans (le_max_left _ _)))) ((totalDegree_mul _ _).trans (Nat.add_le_add
            (factor_deg _ _) ((ih b).trans (le_max_right _ _))))

private theorem gate_bound (D : Graph I T n) : gates D ≤ 4*n := by
  induction D with
  | empty => exact le_rfl
  | push d g ih => cases g <;> simp only [gates] <;> omega

variable [Fintype T] [Fintype J] [Fintype I]

private theorem partition (D : Graph I T n) (r : Fin n) : (∑ t, fold (route t []) D r) = 1 := by
  induction D with
  | empty => exact Fin.elim0 r
  | push d g ih =>
    cases r using Fin.cases with
    | succ j => simp only [fold,Fin.cons_succ]; exact ih j
    | zero =>
      simp only [fold,Fin.cons_zero]
      cases g with
      | output u => simp [route]
      | query i a b =>
        simp only [route,Finset.sum_add_distrib,← Finset.mul_sum,ih,mul_one]
        change (1 + X i : P I) + X i = 1
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem assemble {D : Graph I T n} {r : Fin n} {F : J → P I} {A : T → Leaf I J}
    {d : ℕ} (h : Valid D r F A d) : applySlots (liftClauses D r A) (liftBooleans D r A) F boolEq = 1 := by
  have per (t : T) (j : J) :
      fold (route t ((A t).mask j)) D r * (A t).clause j * F j =
      fold (route t []) D r * ((A t).clause j * (A t).residual j) := by
    rcases (h t).2.1 j with hz|⟨eq,hp⟩
    · simp [hz]
    · rw [eq,extract D t _ _ hp]; ring
  unfold applySlots liftClauses liftBooleans
  simp only [Finset.sum_mul,per]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=I)),← Finset.sum_add_distrib]
  rw [← partition D r]
  apply Finset.sum_congr rfl
  intro t _
  have ht := (h t).1
  unfold applySlots at ht
  simp only [mul_assoc,← Finset.mul_sum,← mul_add,ht,mul_one]

end P06ReadDag
open P06ReadDag MvPolynomial

theorem solution : ∀ (I T J : Type) [DecidableEq I] [DecidableEq T] [Fintype I] [Fintype T] [Fintype J] (n : ℕ) (D : P06ReadDag.Graph I T n) (r : Fin n) (F : J → P06ReadDag.P I) (A : T → P06ReadDag.Leaf I J) (d : ℕ), P06ReadDag.Valid D r F A d → P06ReadDag.Result D r F A d := by
  intro I T J _ _ _ _ _ n D r F A d h
  refine ⟨by simp [applySlots],assemble h,?_,?_,?_⟩
  · intro j
    apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (route_bound D t _ r) ((h t).2.2.1 j))
  · intro i
    apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (route_bound D t [] r) ((h t).2.2.2 i))
  · unfold overhead
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (gate_bound D)) _)
