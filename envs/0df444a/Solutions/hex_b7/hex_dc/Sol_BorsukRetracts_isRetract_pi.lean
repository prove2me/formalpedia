-- Prove2me | solution 1 for BorsukRetracts.isRetract_pi
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:10:59.707943+00:00
-- url     : https://prove2.me/submissions/392260ae-7f9a-4ee5-aba3-93b2a0587b31

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

open BorsukRetracts

theorem solution {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsRetract (A i)) :
    IsRetract (Set.pi Set.univ A) := by
  choose r hr using hA
  refine ⟨⟨fun x => ⟨fun i => (r i (x i) : X i), fun i _ => (r i (x i)).2⟩, ?_⟩, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp ((r i).continuous.comp (continuous_apply i))
  · intro a
    apply Subtype.ext
    funext i
    show ((r i (a.1 i)) : X i) = a.1 i
    have := hr i ⟨a.1 i, a.2 i (Set.mem_univ i)⟩
    rw [this]
