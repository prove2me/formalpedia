-- Prove2me | solution 1 for ElliottHalberstam.inv_card_add_one_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:55.123545+00:00
-- url     : https://prove2.me/submissions/805f0049-59b0-4203-843e-057375a6521b

import Mathlib

open Finset
theorem solution (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ((#S : ℝ) + 1)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h ↦ lt_irrefl _ (hm m h)
    rw [prod_insert hmS, card_insert_of_notMem hmS]
    have ih' := ih fun p hp ↦ hS p (mem_insert_of_mem hp)
    -- `S ⊆ [2, m)`, so `#S + 2 ≤ m`
    have hcard : #S + 2 ≤ m := by
      have hsub : S ⊆ Ico 2 m := fun p hp ↦
        mem_Ico.2 ⟨hS p (mem_insert_of_mem hp), hm p hp⟩
      have := card_le_card hsub
      have hm2 := hS m (mem_insert_self _ _)
      simp at this
      omega
    have hmR : ((#S : ℝ) + 2) ≤ m := by exact_mod_cast hcard
    have hpos : (0 : ℝ) < (#S : ℝ) + 1 := by positivity
    have h1 : ((#S : ℝ) + 1) / ((#S : ℝ) + 2) ≤ 1 - (m : ℝ)⁻¹ := by
      have : (m : ℝ)⁻¹ ≤ ((#S : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) hmR
      have e : ((#S : ℝ) + 1) / ((#S : ℝ) + 2) = 1 - ((#S : ℝ) + 2)⁻¹ := by
        field_simp; ring
      rw [e]; linarith
    calc (((#S + 1 : ℕ) : ℝ) + 1)⁻¹ = ((#S : ℝ) + 1) / ((#S : ℝ) + 2) * ((#S : ℝ) + 1)⁻¹ := by
          push_cast; field_simp; ring
      _ ≤ (1 - (m : ℝ)⁻¹) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) :=
          mul_le_mul h1 ih' (by positivity) (le_trans (by positivity) h1)
