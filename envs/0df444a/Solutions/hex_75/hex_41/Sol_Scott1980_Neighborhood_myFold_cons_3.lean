-- Prove2me | solution 3 for Scott1980.Neighborhood.myFold_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:42.986489+00:00
-- url     : https://prove2.me/submissions/f58ca678-a957-4666-892c-7859f9e810a2

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
theorem solution (e : ℕ) (rest : List ℕ) :
    myFold P qChar cons (e :: rest) = rest.foldl (myStep P qChar cons) (myStep P qChar cons P.masterIdx e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
