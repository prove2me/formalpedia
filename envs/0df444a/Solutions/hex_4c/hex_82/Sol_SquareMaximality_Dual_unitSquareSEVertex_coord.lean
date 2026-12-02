-- Prove2me | solution 1 for SquareMaximality.Dual.unitSquareSEVertex_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:12:22.464123+00:00
-- url     : https://prove2.me/submissions/2bd9731f-a8b0-4dd2-b8a0-1b0ae779d975

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    coord (unitSquareSEVertex h) = (z.1 + 1, z.2) :=
  Classical.choose_spec (ContainsUnitSquare.exists_vertex_of_corner
    (w := (z.1 + 1, z.2)) h ⟨by omega, by omega, by omega, by omega⟩)
end SquareMaximality.Dual
