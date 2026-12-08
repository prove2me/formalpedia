-- Prove2me | solution 4 for Scott1980.Neighborhood.myFold_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:36.857939+00:00
-- url     : https://prove2.me/submissions/906abcbc-4a3b-40ca-8936-177b946bad4c

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
theorem solution (e : ℕ) (rest : List ℕ) :
    myFold P qChar cons (e :: rest) = rest.foldl (myStep P qChar cons) (myStep P qChar cons P.masterIdx e) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rest; try unfold rest.foldl; try unfold myStep; first | rfl | omega | ring | norm_num | simp_all | grind)
