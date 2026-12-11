-- Prove2me | solution 1 for GlobalTheory.KSFrameChange.sum_four_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:35:00.768591+00:00
-- url     : https://prove2.me/submissions/3da0bb90-50e7-462a-b982-b032eed93017

import Mathlib
set_option autoImplicit false
theorem solution {R : Type} [AddCommMonoid R] {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] (F : ι₁ → ι₂ → ι₃ → ι₄ → R) :
    ∑ a, ∑ b, ∑ x, ∑ y, F a b x y = ∑ y, ∑ x, ∑ b, ∑ a, F a b x y := by
  calc ∑ a, ∑ b, ∑ x, ∑ y, F a b x y
      = ∑ a, ∑ b, ∑ y, ∑ x, F a b x y := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ b, ∑ x, F a b x y := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ x, ∑ b, F a b x y := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ a, ∑ x, ∑ b, F a b x y := Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ a, ∑ b, F a b x y := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ b, ∑ a, F a b x y := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
