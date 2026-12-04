-- Prove2me | solution 1 for LefebvreLemmas.alg_normal_inf_commutator_bot_central
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:41:03.34748+00:00
-- url     : https://prove2.me/submissions/a2e91181-26e6-4f0d-8ba6-26d8d8166213

import Mathlib

set_option autoImplicit false
theorem solution {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal] (hH : H ⊓ commutator G = ⊥) :
    H ≤ Subgroup.center G := by
  apply Subgroup.commutator_top_right_eq_bot_iff_le_center.mp
  apply le_bot_iff.mp
  rw [← hH]
  exact le_inf (Subgroup.commutator_le_left H ⊤) (Subgroup.commutator_mono le_top le_rfl)
