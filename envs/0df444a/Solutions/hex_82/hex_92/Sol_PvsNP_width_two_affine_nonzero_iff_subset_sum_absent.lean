-- Prove2me | solution 1 for PvsNP.width_two_affine_nonzero_iff_subset_sum_absent
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:11:58.937747+00:00
-- url     : https://prove2.me/submissions/904f0257-c001-4227-a44c-eff948e0f1f3

import Mathlib

set_option autoImplicit false

namespace PvsNP.WidthTwoSubsetGuard

def amount (choice : ℤ × Bool) : ℤ := if choice.2 then choice.1 else 0

def step (choice : ℤ × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, amount choice; 0, 1]

theorem apply_step (choice : ℤ × Bool) (s : ℤ) :
    (step choice).mulVec ![s, 1] = ![s + amount choice, 1] := by
  ext i
  fin_cases i <;> simp [step, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem trajectory (choices : List (ℤ × Bool)) (offset : ℤ) :
    choices.foldl (fun v choice => (step choice).mulVec v) ![offset, 1] =
      ![offset + (choices.map amount).sum, 1] := by
  induction choices generalizing offset with
  | nil => simp
  | cons choice rest ih =>
      rw [List.foldl_cons, apply_step, ih, List.map_cons, List.sum_cons, add_assoc]

theorem nonzero_iff_no_exact_subset (weights : List ℤ) (target : ℤ) :
    (∀ bits : List Bool, bits.length = weights.length →
      ((weights.zip bits).foldl (fun v choice => (step choice).mulVec v) ![-target, 1]) 0 ≠ 0)
      ↔
    ¬ ∃ bits : List Bool, bits.length = weights.length ∧
      ((weights.zip bits).map amount).sum = target := by
  simp only [trajectory, Matrix.cons_val_zero, not_exists, not_and]
  constructor
  · intro h bits len same
    exact h bits len (by rw [same, neg_add_cancel])
  · intro h bits len zero
    exact h bits len (by omega)

end PvsNP.WidthTwoSubsetGuard

theorem solution (weights : List ℤ) (target : ℤ) :
    let selected := fun choice : ℤ × Bool => if choice.2 then choice.1 else 0
    let update := fun choice =>
      (!![1, selected choice; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)
    (∀ bits : List Bool, bits.length = weights.length →
      ((weights.zip bits).foldl (fun v choice => (update choice).mulVec v) ![-target, 1]) 0 ≠ 0)
      ↔
    ¬ ∃ bits : List Bool, bits.length = weights.length ∧
      ((weights.zip bits).map selected).sum = target := by
  exact PvsNP.WidthTwoSubsetGuard.nonzero_iff_no_exact_subset weights target
