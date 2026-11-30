-- Prove2me | solution 2 for NullConeOccupation.finite_cost_sublevel
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:20:38.863803+00:00
-- url     : https://prove2.me/submissions/d55dc5db-eec1-4990-bdc8-3dc147eb5a42

import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

theorem solution {ι : Type*} (freq : ι → ℝ) (E c : ℝ) (hc : 0 < c)
    (floor : ∀ i, c ≤ freq i) (modes : Finite {i : ι // freq i ≤ E}) :
    Finite {n : ι →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ E} := by
  classical
  letI : Finite {i : ι // freq i ≤ E} := modes
  let State := {n : ι →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ E}
  have component (n : State) (i : ι) (hi : n.val i ≠ 0) : (n.val i : ℝ) * freq i ≤ E := by
    apply le_trans _ n.property
    exact Finset.single_le_sum
      (f := fun j => (n.val j : ℝ) * freq j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hc.le.trans (floor j)))
      (Finsupp.mem_support_iff.mpr hi)
  have bounded (n : State) (i : ι) : n.val i ≤ ⌊E / c⌋₊ := by
    by_cases hi : n.val i = 0
    · simp [hi]
    · apply Nat.le_floor
      apply (le_div_iff₀ hc).mpr
      exact (mul_le_mul_of_nonneg_left (floor i) (Nat.cast_nonneg _)).trans (component n i hi)
  have inactive (n : State) (i : ι) (hi : ¬freq i ≤ E) : n.val i = 0 := by
    by_contra occupied
    have one : (1 : ℝ) ≤ (n.val i : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr occupied)
    have term := mul_le_mul_of_nonneg_right one (hc.le.trans (floor i))
    exact hi ((by simpa using term : freq i ≤ (n.val i : ℝ) * freq i).trans (component n i occupied))
  let encode (n : State) (i : {j : ι // freq j ≤ E}) : Fin (⌊E / c⌋₊ + 1) :=
    ⟨n.val i.val, Nat.lt_succ_of_le (bounded n i.val)⟩
  apply Finite.of_injective encode
  intro x y eq
  apply Subtype.ext
  ext i
  by_cases hi : freq i ≤ E
  · exact congrArg Fin.val (congrFun eq ⟨i,hi⟩)
  · rw [inactive x i hi, inactive y i hi]
