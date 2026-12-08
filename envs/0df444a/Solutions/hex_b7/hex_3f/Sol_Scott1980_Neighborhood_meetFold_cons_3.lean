-- Prove2me | solution 3 for Scott1980.Neighborhood.meetFold_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:57.592642+00:00
-- url     : https://prove2.me/submissions/8c9cdc81-8df1-465d-a471-66c5d086de2c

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
  | (try unfold rest; try unfold rest.foldl; try unfold meetStep; first | rfl | omega | ring | norm_num | simp_all | grind)
