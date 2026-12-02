-- Prove2me | solution 1 for SquareMaximality.Dual.completeSquareSEVertex_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:28:58.15044+00:00
-- url     : https://prove2.me/submissions/f5848b74-6449-4499-94b3-be0dfda54efd

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Theorems.hex_ea.hex_6e.Thm_SquareMaximality_Dual_HalfPlaneResistanceBound_square_multiplier

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {κ : ℝ} (h : HalfPlaneResistanceBound κ)
    {V : Type} [Fintype V]
    (G : SimpleGraph V) (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hv : ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) ∈
      completeSquareSEVertices G coord) :
    Real.exp κ ≤ wordsPrefixMultiplier G coord k := by
  classical
  rcases (Finset.mem_filter.mp hv).2 with ⟨z, hsquare, hcoord⟩
  exact h.square_multiplier G coord k hk z hLattice hsquare hcoord
end SquareMaximality.Dual
