-- Prove2me | solution 1 for AutobidInapprox.scale_invariance_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:19:45.748949+00:00
-- url     : https://prove2.me/submissions/78a3eac4-8a5e-46c8-ab14-2c27acec3f75

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

theorem fold_max_mul_aux'' {α : Type} (s : Finset α) (f : α → ℝ) (η : ℝ) (hη : 0 ≤ η) :
    s.fold max 0 (fun a => η * f a) = η * s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, ih, mul_max_of_nonneg _ _ hη]

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (η : ℝ) (hη : 0 < η) (m : N → ℝ) (x : N → S → ℝ) :
    I.IsEquilibrium m x ↔
      ({ val := fun i j => η * I.val i j, M := I.M, reserve := fun j => η * I.reserve j,
         signal := fun i j => η * I.signal i j } : Instance N S).IsEquilibrium m x := by
  set J : Instance N S := ⟨fun i j => η * I.val i j, I.M, fun j => η * I.reserve j, fun i j => η * I.signal i j⟩ with hJ
  have hbid : ∀ i j, J.bid m i j = η * I.bid m i j := by
    intro i j; simp only [Instance.bid, hJ]; ring
  have hho : ∀ i j, J.highestOther m i j = η * I.highestOther m i j := by
    intro i j
    unfold Instance.highestOther
    simp_rw [hbid]
    exact fold_max_mul_aux'' _ _ η hη.le
  have heff : ∀ i j, J.effReserve i j = η * I.effReserve i j := by
    intro i j
    simp only [Instance.effReserve, hJ]
    exact (mul_max_of_nonneg _ _ hη.le).symm
  have hprice : ∀ i j, J.price m i j = η * I.price m i j := by
    intro i j
    simp only [Instance.price, heff, hho]
    exact (mul_max_of_nonneg _ _ hη.le).symm
  have htop : ∀ i j, J.IsTopBid m i j ↔ I.IsTopBid m i j := by
    intro i j
    simp only [Instance.IsTopBid, hbid]
    exact forall_congr' fun i' => mul_le_mul_iff_right₀ hη
  have hval : ∀ i j, J.val i j = η * I.val i j := fun _ _ => rfl
  have hM : J.M = I.M := rfl
  have hsum : ∀ (g : N → S → ℝ) i, (∑ j, x i j * (η * g i j)) = η * ∑ j, x i j * g i j := by
    intro g i; rw [Finset.mul_sum]; congr 1; ext j; ring
  have hle : ∀ a b : ℝ, η * a ≤ η * b ↔ a ≤ b := fun a b => mul_le_mul_iff_right₀ hη
  have hpos : ∀ a : ℝ, 0 < η * a ↔ 0 < a := fun a => mul_pos_iff_of_pos_left hη
  have heq : ∀ a b : ℝ, η * a = η * b ↔ a = b := fun a b => mul_right_inj' hη.ne'
  unfold Instance.IsEquilibrium
  simp only [hM, htop, hprice, hval, hsum, hbid, heff, hle, hpos, heq]
