-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.cheapest_reported_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:35.800563+00:00
-- url     : https://prove2.me/submissions/bf19a73b-7dd4-40a8-b9b9-25325f20f84c

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution {V : Type} [DecidableEq V] (r : V) (f : Finset V → ℝ) (T : Finset V)
    (val : V → ℝ) (U : ℝ)
    -- every nonroot vertex is a terminal
    (hT : ∀ v, v ≠ r → v ∈ T)
    -- val t is the pair value of t: a lower bound for sides containing t, and attained
    (hlb : ∀ t ∈ T, ∀ X : Finset V, t ∈ X → r ∉ X → val t ≤ f X)
    (hatt : ∀ t ∈ T, ∃ X : Finset V, t ∈ X ∧ r ∉ X ∧ f X = val t)
    -- the batch reports some value below U
    (hrep : ∃ t ∈ T, val t < U) :
    ∃ t ∈ T, val t < U ∧
      -- the cheapest reported value is the least over all terminals
      (∀ s ∈ T, val t ≤ val s) ∧
      -- and its cut is a global rooted optimum
      ∃ X : Finset V, t ∈ X ∧ r ∉ X ∧ f X = val t ∧
        ∀ Y : Finset V, r ∉ Y → Y.Nonempty → f X ≤ f Y := by
  classical
  have hne : (T.filter fun t => val t < U).Nonempty := by
    obtain ⟨t, ht, hv⟩ := hrep
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hv⟩⟩
  obtain ⟨t, htm, hmin⟩ := Finset.exists_min_image _ val hne
  rw [Finset.mem_filter] at htm
  have hall : ∀ s ∈ T, val t ≤ val s := by
    intro s hs
    by_cases h : val s < U
    · exact hmin s (Finset.mem_filter.mpr ⟨hs, h⟩)
    · push Not at h; linarith [htm.2]
  obtain ⟨X, htX, hrX, hfX⟩ := hatt t htm.1
  refine ⟨t, htm.1, htm.2, hall, X, htX, hrX, hfX, ?_⟩
  intro Y hrY ⟨y, hy⟩
  have hyr : y ≠ r := fun h => hrY (h ▸ hy)
  have hyT := hT y hyr
  rw [hfX]
  exact le_trans (hall y hyT) (hlb y hyT Y hy hrY)
