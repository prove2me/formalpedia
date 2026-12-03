-- Prove2me | solution 1 for almost_nav_theorem3_fails_with_ties
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:31:27.668164+00:00
-- url     : https://prove2.me/submissions/cad0e647-4c55-4bdc-b9e8-6646cfcc07d4

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

/-- Without a no-ties assumption Theorem 3 fails: for the discrete metric on 20 points and
γ = 1/2, every 1/2-almost navigable graph has more than 4n/(1-γ) = 160 edges. -/
theorem solution :
    ∃ (d : Fin 20 → Fin 20 → ℝ), IsDistance d ∧
      ∀ G : Graph (Fin 20), IsAlmostNavigable d G (1 / 2) →
        4 / (1 - 1 / 2) * (20 : ℝ) < (numEdges G : ℝ) := by
  refine ⟨fun x y => if x = y then 0 else 1, ⟨fun p => by simp, fun p r h => by simp [h]⟩, ?_⟩
  intro G hG
  -- For the discrete metric, an edge (p, s) only makes progress towards r when s = r.
  have hsub : ∀ p, progressSet (fun x y : Fin 20 => if x = y then (0:ℝ) else 1) G p ⊆ G p := by
    intro p r hr
    simp only [progressSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨s, hs, hlt⟩ := hr
    by_cases hsr : s = r
    · subst hsr
      exact hs
    · by_cases hpr : p = r <;> simp only [hsr, hpr, if_true, if_false] at hlt <;> norm_num at hlt
  -- Hence every out-degree is at least ⌈19/2⌉ = 10.
  have hdeg : ∀ p, 10 ≤ (G p).card := by
    intro p
    have h1 := hG p
    have h2 : ((progressSet (fun x y : Fin 20 => if x = y then (0:ℝ) else 1) G p).card : ℝ)
        ≤ (G p).card := by
      exact_mod_cast Finset.card_le_card (hsub p)
    simp only [Fintype.card_fin] at h1
    norm_num at h1
    by_contra hc
    have h9 : (G p).card ≤ 9 := by omega
    have : ((G p).card : ℝ) ≤ 9 := by exact_mod_cast h9
    linarith
  have hsum : 200 ≤ numEdges G := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 20))) fun v _ => hdeg v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have h200 : (200:ℝ) ≤ numEdges G := by exact_mod_cast hsum
  have h160 : (4:ℝ) / (1 - 1 / 2) * 20 = 160 := by norm_num
  rw [h160]
  linarith
