-- Prove2me | solution 1 for FranklWang2026.cross_union_prod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:03:14.382275+00:00
-- url     : https://prove2.me/submissions/5c26cce4-4533-4e87-a733-bc8408f3e99a

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
open FranklWang2026

open Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (X : Finset α) (G H : Finset (Finset α))
    (hG : ∀ A ∈ G, A ⊆ X) (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    (G.card : ℝ) * H.card ≤ (2 : ℝ) ^ (2 * X.card) / 4 := by
  classical
  have hsub : ∀ B ∈ H, X \ (X \ B) = B := fun B hB => Finset.sdiff_sdiff_eq_self (hH B hB)
  set H' := H.image (fun B => X \ B) with hH'
  have hcardH' : H'.card = H.card := Finset.card_image_of_injOn (by
    intro B hB C hC h
    simp only at h
    rw [← hsub B (Finset.mem_coe.mp hB), ← hsub C (Finset.mem_coe.mp hC), h])
  have hdisj : Disjoint G H' := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA'
    exact hc _ hA B hB (Finset.sdiff_union_of_subset (hH B hB))
  have hU : G ∪ H' ⊆ X.powerset := by
    intro A hA
    rw [Finset.mem_powerset]
    rcases Finset.mem_union.mp hA with h | h
    · exact hG A h
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h
      exact Finset.sdiff_subset
  have hle : G.card + H.card ≤ 2 ^ X.card := by
    rw [← hcardH', ← Finset.card_union_of_disjoint hdisj, ← Finset.card_powerset]
    exact Finset.card_le_card hU
  have h1 : (G.card : ℝ) + H.card ≤ 2 ^ X.card := by exact_mod_cast hle
  have h0 : (0 : ℝ) ≤ G.card + H.card := by positivity
  rw [pow_mul']
  nlinarith [sq_nonneg ((G.card : ℝ) - H.card), mul_self_le_mul_self h0 h1]


