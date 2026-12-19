-- Prove2me | solution 1 for DomainRelationships.independent_traceable
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:10:24.34253+00:00
-- url     : https://prove2.me/submissions/03da41e8-b3ff-4920-a64c-3ba1960dd143

import Mathlib
import Definitions.hex_e2.hex_0d.Def_DomainRelationships_Defs

set_option autoImplicit false
open DomainRelationships

theorem solution : ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    Traceable X Y (Set.univ : Set (X × Y))) := by
  intro claim
  obtain ⟨V, _, h⟩ := (claim Unit Empty).1 Set.univ isOpen_univ
  have hmem : () ∈ Prod.fst '' (V ∩ Set.univ) := h ▸ Set.mem_univ ()
  obtain ⟨p, _, _⟩ := hmem
  exact p.2.elim
