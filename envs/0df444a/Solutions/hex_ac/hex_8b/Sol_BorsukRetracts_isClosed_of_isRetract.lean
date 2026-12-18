-- Prove2me | solution 1 for BorsukRetracts.isClosed_of_isRetract
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:10:54.330964+00:00
-- url     : https://prove2.me/submissions/8f4944ba-d6ee-404d-89b5-9b18a2808507

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

open BorsukRetracts

theorem solution {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsRetract A) : IsClosed A := by
  obtain ⟨r, hr⟩ := hA
  have : A = {x | ((r x : A) : X) = x} := by
    ext x
    constructor
    · intro hx
      show ((r x : A) : X) = x
      have := hr ⟨x, hx⟩
      simp [this]
    · intro hx
      rw [← hx.out]
      exact (r x).2
  rw [this]
  exact isClosed_eq (continuous_subtype_val.comp r.continuous) continuous_id
