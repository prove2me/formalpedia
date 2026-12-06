-- Prove2me | solution 1 for GlobalTheory.ProjLift.conv_coeff_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:10:59.78171+00:00
-- url     : https://prove2.me/submissions/8328302f-f3de-4afe-a7e8-b3ebef121ce7

import Mathlib
set_option autoImplicit false

theorem solution {H : Type} [Group H] [Fintype H] {e : MonoidAlgebra ℂ H} (he : e * e = e) (g : H) :
    ∑ a, e.coeff a * e.coeff (a⁻¹ * g) = e.coeff g := by
  classical
  have h := congr_arg (fun x : MonoidAlgebra ℂ H => x.coeff g) he
  rw [MonoidAlgebra.coeff_mul] at h
  rw [← h]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rw [Finset.sum_eq_single (a⁻¹ * g)]
  · simp
  · intro b _ hne
    have : a * b ≠ g := fun hab => hne (by rw [← hab, inv_mul_cancel_left])
    simp [this]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
