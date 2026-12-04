-- Prove2me | solution 1 for measurableFiniteCutoffsExhaustLifetimeV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:59:23.891313+00:00
-- url     : https://prove2.me/submissions/0b69eab7-fb81-484e-b9b1-b364a7a2353f

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ r : Nat → WithTop NNReal → NNReal,
      (∀ n, Measurable (r n)) ∧ (∀ n, (Set.range (r n)).Finite) ∧
      (∀ l, Monotone (fun n => r n l)) ∧
      (∀ n l, 0 < l → (r n l : WithTop NNReal) < l) ∧
      (∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l → ∃ n, a ≤ r n l) := by
  let r : Nat → WithTop NNReal → NNReal := fun n l =>
    (Finset.range n).sup (fun i => if (v i : WithTop NNReal) < l then v i else 0)
  have hrs (n : Nat) (l : WithTop NNReal) : r (n+1) l =
      max (r n l) (if (v n : WithTop NNReal) < l then v n else 0) := by
    rw [show r (n+1) l = (Finset.range (n+1)).sup
      (fun i => if (v i : WithTop NNReal) < l then v i else 0) from rfl,
      Finset.range_add_one,Finset.sup_insert,sup_comm]
  have hm (n : Nat) : Measurable (r n) := by
    induction n with
    | zero => change Measurable (fun _ : WithTop NNReal => (0 : NNReal)); exact measurable_const
    | succ n ih =>
      have he : r (n+1) = fun l => max (r n l) (if (v n : WithTop NNReal) < l then v n else 0) :=
        funext (hrs n)
      rw [he]
      exact ih.max (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  have hr (n : Nat) : (Set.range (r n)).Finite := by
    induction n with
    | zero => change (Set.range (fun _ : WithTop NNReal => (0 : NNReal))).Finite; exact Set.finite_range_const
    | succ n ih =>
      apply (ih.union (Set.finite_singleton (v n))).subset
      rintro _ ⟨l,rfl⟩
      rw [hrs]
      by_cases hl : (v n : WithTop NNReal) < l
      · rw [if_pos hl]
        rcases le_total (r n l) (v n) with hn|hn
        · exact Or.inr (max_eq_right hn)
        · exact Or.inl ⟨l,(max_eq_left hn).symm⟩
      · rw [if_neg hl,max_eq_left (show 0 ≤ r n l from bot_le)]
        exact Or.inl ⟨l,rfl⟩
  have hmono (l : WithTop NNReal) : Monotone (fun n => r n l) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hrs]
    exact le_max_left _ _
  have hBelow (n : Nat) (l : WithTop NNReal) (hl : 0 < l) : (r n l : WithTop NNReal) < l := by
    induction n with
    | zero => exact hl
    | succ n ih =>
      rw [hrs]
      by_cases hv : (v n : WithTop NNReal) < l
      · rw [if_pos hv]
        rcases le_total (r n l) (v n) with hn|hn
        · rwa [max_eq_right hn]
        · rwa [max_eq_left hn]
      · rw [if_neg hv,max_eq_left (show 0 ≤ r n l from bot_le)]
        exact ih
  refine ⟨r,hm,hr,hmono,hBelow,?_⟩
  intro a l ha
  obtain ⟨k,hk,hl⟩ := hDense a l ha
  refine ⟨k+1,hk.trans ?_⟩
  rw [hrs,if_pos hl]
  exact le_max_right _ _
