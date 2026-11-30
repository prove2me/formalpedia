-- Prove2me | solution 2 for Scott1980.Neighborhood.Ring.IFamily_eq_of_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:51.706159+00:00
-- url     : https://prove2.me/submissions/7200dbe3-71ef-4711-aab6-95509ff87a02

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic
import Definitions.hex_f3.hex_5c.Def_Scott1980_Neighborhood_Exercise126

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Ring
open NeighborhoodSystem
variable {A : Type*} [CommRing A]
namespace Scott1980.Neighborhood.Ring
theorem _root_.solution {F₁ F₂ : Finset A}
    (h : Ideal.span (↑F₁ : Set A) = Ideal.span (↑F₂ : Set A)) : IFamily F₁ = IFamily F₂ := by
  apply Set.Subset.antisymm
  · exact (IFamily_subset_iff F₁ F₂).mpr (by rw [h]; exact Ideal.subset_span)
  · exact (IFamily_subset_iff F₂ F₁).mpr (by rw [← h]; exact Ideal.subset_span)
end Scott1980.Neighborhood.Ring
