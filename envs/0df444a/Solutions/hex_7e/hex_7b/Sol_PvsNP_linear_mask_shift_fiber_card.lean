-- Prove2me | solution 1 for PvsNP.linear_mask_shift_fiber_card
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T03:14:14.786076+00:00
-- url     : https://prove2.me/submissions/0d87400d-e5c4-4fa2-8515-ab945206d674

import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

theorem solution {Input Output : Type}
    [AddGroup Input] [AddGroup Output] [Fintype Input] [DecidableEq Output]
    (mask : Input →+ Output) (first second observed : Output)
    (translation : Input) (offset : mask translation + second = first) :
    (Finset.univ.filter (fun x : Input => mask x + first = observed)).card =
      (Finset.univ.filter (fun x : Input => mask x + second = observed)).card := by
  have shift (x : Input) : mask (x + translation) + second = mask x + first := by
    rw [map_add, add_assoc, offset]
  apply Finset.card_bij' (fun x _ => x + translation) (fun x _ => x - translation)
  · intro x hx
    have equality := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (shift x).trans equality⟩
  · intro x hx
    have equality := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← shift, sub_add_cancel]
      exact equality⟩
  · intro x _
    exact add_sub_cancel_right x translation
  · intro x _
    exact sub_add_cancel x translation

#print axioms solution
