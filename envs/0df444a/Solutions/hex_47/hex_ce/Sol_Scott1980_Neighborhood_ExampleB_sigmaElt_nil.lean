-- Prove2me | solution 1 for Scott1980.Neighborhood.ExampleB.sigmaElt_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:54:09.850241+00:00
-- url     : https://prove2.me/submissions/fa74738b-d2c5-410e-aef4-c76a6064d475

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem solution (x : B.Element) : sigmaElt [] x = x := by
  have hp : ∀ X : Set Str, prepend [] X = X := by
    intro X; ext w; simp
  apply Element.ext
  intro Y
  show (B.mem Y ∧ ∃ X, x.mem X ∧ prepend [] X ⊆ Y) ↔ x.mem Y
  constructor
  · rintro ⟨hY, X, hX, hs⟩
    rw [hp] at hs
    exact x.up_mem hX hY hs
  · intro h
    exact ⟨x.sub h, Y, h, by rw [hp]⟩

