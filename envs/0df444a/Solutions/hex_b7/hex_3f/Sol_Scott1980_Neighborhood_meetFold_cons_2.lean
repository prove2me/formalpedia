-- Prove2me | solution 2 for Scott1980.Neighborhood.meetFold_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:18.023292+00:00
-- url     : https://prove2.me/submissions/6c7402c7-7f46-4612-8da6-c1648ac2d250

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)
theorem solution (i : ℕ) (rest : List ℕ) :
    meetFold P cons (i :: rest) = (rest.foldl (meetStep P cons) (meetStep P cons
      (Nat.pair 1 P.masterIdx) i)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
