-- Prove2me | solution 1 for NUS.exists_derangement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:38:07.458263+00:00
-- url     : https://prove2.me/submissions/b896f74c-b64a-486d-b233-f1fed618ed1d

import Mathlib
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement

set_option autoImplicit false
open NUS
namespace NUS
theorem _root_.solution (α : Type*) [Fintype α] [DecidableEq α]
    (h : 2 ≤ Fintype.card α) : ∃ π : Equiv.Perm α, ∀ x, π x ≠ x := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 2 := ⟨Fintype.card α - 2, by omega⟩
  let e : α ≃ Fin (k + 2) := Fintype.equivFinOfCardEq hk
  refine ⟨e.trans ((finRotate (k + 2)).trans e.symm), fun x hx => ?_⟩
  replace hx := congrArg e hx
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, finRotate_apply] at hx
  have h1 : (1 : Fin (k + 2)) = 0 :=
    add_left_cancel (show e x + 1 = e x + 0 by rw [add_zero]; exact hx)
  rw [Fin.one_eq_zero_iff] at h1
  omega
end NUS
