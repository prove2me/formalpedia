-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62Regular.mem_treeLang
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:50.961997+00:00
-- url     : https://prove2.me/submissions/8fb94d3f-69c1-42ad-a3fb-604942f0fe51

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
theorem solution {a : Tree n} {σ : List (Fin n)} : σ ∈ treeLang a ↔ a σ = true := by 
  exact Iff.rfl
