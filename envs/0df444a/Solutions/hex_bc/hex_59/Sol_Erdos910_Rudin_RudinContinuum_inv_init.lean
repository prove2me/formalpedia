-- Prove2me | solution 1 for Erdos910.Rudin.RudinContinuum.inv_init
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:22.404435+00:00
-- url     : https://prove2.me/submissions/033eb252-18a9-4313-ac3f-3d19048ea4bc

import Mathlib
import Definitions.hex_42.hex_50.Def_Rudin_Interface

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E]

variable {K : Set E} {p q : E}

theorem subset_composant {C : Set E} (hC : IsContinuum C) (hpC : p ∈ C) (hCK : C ⊆ K)
    (hne : C ≠ K) : C ⊆ composant K p :=
  fun _ hx => ⟨C, ⟨hC, hpC, hCK, hne⟩, hx⟩

theorem mem_composant_self (hK : K.Nontrivial) (hp : p ∈ K) : p ∈ composant K p := by
  refine subset_composant ⟨isCompact_singleton, isConnected_singleton⟩ rfl
    (singleton_subset_iff.2 hp) ?_ rfl
  rintro rfl
  exact hK.not_subsingleton subsingleton_singleton

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinContinuum
variable (R : RudinContinuum E)
theorem solution : R.Inv R.init where
  sub := empty_subset _
  h1 := Set.empty_disjoint _
  h2 := fun _ h => absurd h (notMem_empty _)
  h3 := countable_empty
  h4c := R.bad_countable.image _
  h4 := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨_, ⟨p, hp, rfl⟩, hx⟩
  bad := fun p hp => mem_iUnion₂.2 ⟨p, hp, mem_composant_self R.nontrivial (R.bad_sub hp)⟩
  h5 := by
    rintro S - K ⟨p, hp, rfl⟩
    exact Or.inr (Or.inl ⟨p, R.bad_sub hp, rfl⟩)
