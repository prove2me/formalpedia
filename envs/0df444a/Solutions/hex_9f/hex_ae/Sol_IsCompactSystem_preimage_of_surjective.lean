-- Prove2me | solution 1 for IsCompactSystem.preimage_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:54:42.869535+00:00
-- url     : https://prove2.me/submissions/beab4272-1486-4641-9290-8f31b8c82b9a

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

open Set
open IsCompactSystem
variable {α : Type*} {S : Set (Set α)}

variable {𝓧 𝓨 𝓚 𝓚' ι : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)} {s t : Set 𝓧} {f : ℕ → Set 𝓧}

theorem solution {f : 𝓚' → 𝓚} (hf : Function.Surjective f)
    {S : Set (Set 𝓚')} (hS : IsCompactSystem S) :
    IsCompactSystem {t : Set 𝓚 | f ⁻¹' t ∈ S} := by
  intro C hC hInter
  have hpre : ⋂ i, f ⁻¹' C i = ∅ := by
    rw [← Set.preimage_iInter, hInter, Set.preimage_empty]
  obtain ⟨n, hn⟩ := hS (fun i => f ⁻¹' C i) hC hpre
  refine ⟨n, ?_⟩
  have hn' : f ⁻¹' dissipate C n = ∅ := by
    rw [dissipate_def]
    simp_rw [Set.preimage_iInter]
    exact hn
  rw [Set.eq_empty_iff_forall_notMem] at hn' ⊢
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  exact hn' x hy
