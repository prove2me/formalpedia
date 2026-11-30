-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.fixElement_iterTwice
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:17:21.632562+00:00
-- url     : https://prove2.me/submissions/d21bb979-49de-49d3-ac5d-6e178075e95f

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) :
    f.fixElement = (f.comp f).fixElement  := by
  have h : ∀ n, (f.comp f).iterMap n = f.iterMap (2 * n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (f.comp f).comp ((f.comp f).iterMap n) = f.comp (f.comp (f.iterMap (2 * n)))
      rw [ih, ApproximableMap.comp_assoc]
  apply NeighborhoodSystem.Element.ext
  intro X
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [h]
    exact ApproximableMap.rel_master_mono f (by omega) hn
  · rintro ⟨n, hn⟩
    rw [h] at hn
    exact ⟨2 * n, hn⟩

