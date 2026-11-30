-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.sigma_ne_containsZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:00.973385+00:00
-- url     : https://prove2.me/submissions/93c27dc9-e39f-4797-b24d-f1b4ac00f5e5

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Theorems.hex_26.hex_82.Thm_Scott1980_Neighborhood_Exercise722_mem_denote_sigma

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution : denote .sigma ≠ denote containsZero := by
  intro h
  have h1 : ([true] : List Bool) ∈ denote .sigma := mem_denote_sigma _
  rw [h] at h1
  exact absurd h1 (by decide)
end Scott1980.Neighborhood.Exercise722
