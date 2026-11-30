-- Prove2me | solution 1 for PvsNP.subgroup_power_labels_injective
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:41:07.440713+00:00
-- url     : https://prove2.me/submissions/d6ccb98e-a57d-4ea6-a4fa-48df06ab38e2

import Mathlib

set_option autoImplicit false

theorem solution {G High : Type*} [Group G] {D : ℕ}
    (subgroup : Subgroup G) (base : G) (label : High → G)
    (inSubgroup : ∀ a, label a ∈ subgroup) (labelInjective : Function.Injective label)
    (separated : ∀ k, 0 < k → k < D → base ^ k ∉ subgroup) :
    Function.Injective (fun pair : High × Fin D => label pair.1 * base ^ pair.2.val) := by
  have noEarlier {a b : High} {i j : Fin D} (earlier : i < j)
      (same : label a * base ^ i.val = label b * base ^ j.val) : False := by
    have power : base ^ j.val = base ^ (j.val - i.val) * base ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt earlier)]
    rw [power, ← mul_assoc] at same
    have labelEq := mul_right_cancel same
    have quotient : base ^ (j.val - i.val) = (label b)⁻¹ * label a := by
      rw [labelEq, inv_mul_cancel_left]
    exact separated _ (Nat.sub_pos_of_lt earlier) ((Nat.sub_le _ _).trans_lt j.isLt)
      (quotient.symm ▸ subgroup.mul_mem (subgroup.inv_mem (inSubgroup b)) (inSubgroup a))
  rintro ⟨a, i⟩ ⟨b, j⟩ same
  change label a * base ^ i.val = label b * base ^ j.val at same
  have equalOrd : i = j := by
    rcases lt_trichotomy i j with earlier | equal | later
    · exact (noEarlier earlier same).elim
    · exact equal
    · exact (noEarlier later same.symm).elim
  subst j
  have equalLabel := labelInjective (mul_right_cancel same)
  rw [equalLabel]

#print axioms solution
