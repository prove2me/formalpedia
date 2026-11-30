-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_ii
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:13:22.07519+00:00
-- url     : https://prove2.me/submissions/9074e7c1-0263-4fde-9717-6f0a090ecf3a

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
theorem _root_.solution {n m k : ℕ} (h1 : I.INCL n m) (h2 : I.INCL m k) : I.INCL n k  := by
  exact I.incl_trans h1 h2

