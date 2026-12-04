-- Prove2me | solution 2 for LefebvreLemmas.alg_normal_inf_commutator_bot_central
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:42:53.949486+00:00
-- url     : https://prove2.me/submissions/b3ee19de-48ae-4a9b-8dd9-c4cc925597ed

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal] (hH : H ⊓ commutator G = ⊥) :
    H ≤ Subgroup.center G := by
  intro h hh
  rw [Subgroup.mem_center_iff]
  intro g
  have c1 : h * g * h⁻¹ * g⁻¹ ∈ H := by
    have h1 := H.mul_mem hh (hN.conj_mem h⁻¹ (H.inv_mem hh) g)
    simpa [mul_assoc] using h1
  have c2 : h * g * h⁻¹ * g⁻¹ ∈ commutator G := by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top h) (Subgroup.mem_top g)
  have c3 : h * g * h⁻¹ * g⁻¹ ∈ H ⊓ commutator G := ⟨c1, c2⟩
  rw [hH, Subgroup.mem_bot] at c3
  calc g * h = (h * g * h⁻¹ * g⁻¹)⁻¹ * (h * g) := by group
    _ = h * g := by rw [c3, inv_one, one_mul]
