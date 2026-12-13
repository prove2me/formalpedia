-- Prove2me | solution 1 for Erdos910.Rudin.Chain.inter_link_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:08.963637+00:00
-- url     : https://prove2.me/submissions/348cc6f7-5456-49e9-b4ec-b4032b9f0586

import Mathlib
import Definitions.hex_36.hex_02.Def_Rudin_Continuum_Existence
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

theorem isClosed_link {i : ℕ} (hi : i < Γ.len) : IsClosed (Γ.link i) := (Γ.isCompact_link hi).isClosed

theorem disjoint_link {i j : ℕ} (hj : j < Γ.len) (hij : i + 1 < j) : Disjoint (Γ.link i) (Γ.link j) := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty,
    Γ.inter_nonempty_iff i (by omega) j hj]
  omega

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

end RudinSeq

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.Chain
variable (Γ : Chain E)
theorem solution {C : Set E} (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) {i j k : ℕ}
    (hj : j < Γ.len) (hik : i ≤ k) (hkj : k ≤ j) (hi' : (C ∩ Γ.link i).Nonempty)
    (hj' : (C ∩ Γ.link j).Nonempty) : (C ∩ Γ.link k).Nonempty := by
  by_contra hk
  rw [not_nonempty_iff_eq_empty] at hk
  have hik' : i < k := lt_of_le_of_ne hik fun h => by rw [h, hk] at hi'; exact hi'.ne_empty rfl
  have hkj' : k < j := lt_of_le_of_ne hkj fun h => by rw [← h, hk] at hj'; exact hj'.ne_empty rfl
  set F₁ := ⋃ l ∈ Finset.range k, Γ.link l
  set F₂ := ⋃ l ∈ Finset.Ioo k Γ.len, Γ.link l
  have hF₁ : IsClosed F₁ := isClosed_biUnion_finset fun l hl =>
    Γ.isClosed_link (by simp at hl; omega)
  have hF₂ : IsClosed F₂ := isClosed_biUnion_finset fun l hl =>
    Γ.isClosed_link (by simp at hl; omega)
  rw [isPreconnected_closed_iff] at hC
  have hcov : C ⊆ F₁ ∪ F₂ := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (hCs hx)
    rcases lt_trichotomy l k with h | rfl | h
    · exact Or.inl (mem_biUnion (Finset.mem_range.2 h) hxl)
    · exact absurd (⟨x, hx, hxl⟩ : (C ∩ Γ.link l).Nonempty) (by rw [hk]; simp)
    · exact Or.inr (mem_biUnion (Finset.mem_Ioo.2 ⟨h, hl⟩) hxl)
  have h₁ : (C ∩ F₁).Nonempty := by
    obtain ⟨x, hx, hxi⟩ := hi'
    exact ⟨x, hx, mem_biUnion (Finset.mem_range.2 hik') hxi⟩
  have h₂ : (C ∩ F₂).Nonempty := by
    obtain ⟨x, hx, hxj⟩ := hj'
    exact ⟨x, hx, mem_biUnion (Finset.mem_Ioo.2 ⟨hkj', hj⟩) hxj⟩
  obtain ⟨x, hxC, hx₁, hx₂⟩ := hC F₁ F₂ hF₁ hF₂ hcov h₁ h₂
  simp only [F₁, F₂, mem_iUnion, Finset.mem_range, Finset.mem_Ioo] at hx₁ hx₂
  obtain ⟨l, hl, hxl⟩ := hx₁
  obtain ⟨l', ⟨hl', hl'len⟩, hxl'⟩ := hx₂
  exact (Γ.disjoint_link hl'len (by omega)).le_bot ⟨hxl, hxl'⟩
