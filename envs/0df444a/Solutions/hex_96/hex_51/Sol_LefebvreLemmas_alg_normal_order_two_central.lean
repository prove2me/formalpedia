-- Prove2me | solution 1 for LefebvreLemmas.alg_normal_order_two_central
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:04.180132+00:00
-- url     : https://prove2.me/submissions/b2240ad7-6b51-4c33-a988-3c5c13087195

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal] (hH : Nat.card H = 2) :
    H ≤ Subgroup.center G := by
  intro t ht
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases ht1 : t = 1
  · simp [ht1]
  have hc : g * t * g⁻¹ ∈ H := hN.conj_mem t ht g
  have hc1 : g * t * g⁻¹ ≠ 1 := by
    intro h1
    apply ht1
    calc t = g⁻¹ * (g * t * g⁻¹) * g := by group
      _ = 1 := by rw [h1]; group
  have key : ∀ a b : H, a ≠ 1 → b ≠ 1 → a = b := by
    intro a b ha hb
    obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.mp hH
    have mem : ∀ z : H, z = x ∨ z = y := fun z => by
      have hz : z ∈ ({x, y} : Set H) := hu ▸ Set.mem_univ z
      simpa using hz
    rcases mem 1 with h1 | h1 <;> rcases mem a with h2 | h2 <;> rcases mem b with h3 | h3 <;>
      simp_all
  have e := congrArg Subtype.val (key ⟨g * t * g⁻¹, hc⟩ ⟨t, ht⟩
    (fun h' => hc1 (by simpa using congrArg Subtype.val h'))
    (fun h' => ht1 (by simpa using congrArg Subtype.val h')))
  simp only at e
  calc g * t = (g * t * g⁻¹) * g := by group
    _ = t * g := by rw [e]
