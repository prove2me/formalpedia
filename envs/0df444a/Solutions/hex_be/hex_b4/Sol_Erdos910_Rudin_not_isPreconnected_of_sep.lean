-- Prove2me | solution 1 for Erdos910.Rudin.not_isPreconnected_of_sep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:32:15.349576+00:00
-- url     : https://prove2.me/submissions/4a20a78d-36d9-4536-a967-bf778e07eb00

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]
theorem solution {Y P₁ P₂ : Set X} (hY : Y = P₁ ∪ P₂)
    (h1 : Disjoint (closure P₁) P₂) (h2 : Disjoint P₁ (closure P₂)) (n1 : P₁.Nonempty)
    (n2 : P₂.Nonempty) : ¬ IsPreconnected Y := by
  intro hpc
  obtain ⟨x, hxY, hx1, hx2⟩ := hpc (closure P₂)ᶜ (closure P₁)ᶜ isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl
    (by
      rw [hY]; rintro x (hx | hx)
      · exact Or.inl (disjoint_left.1 h2 hx)
      · exact Or.inr (disjoint_right.1 h1 hx))
    (by obtain ⟨x, hx⟩ := n1; exact ⟨x, hY ▸ Or.inl hx, disjoint_left.1 h2 hx⟩)
    (by obtain ⟨x, hx⟩ := n2; exact ⟨x, hY ▸ Or.inr hx, disjoint_right.1 h1 hx⟩)
  rw [hY] at hxY
  rcases hxY with h | h
  · exact hx2 (subset_closure h)
  · exact hx1 (subset_closure h)
