-- Prove2me | solution 1 for SquareMaximality.Dual.wordsPrefixGraph_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:21:17.898617+00:00
-- url     : https://prove2.me/submissions/b58b6097-9ff5-417f-9a81-4ce7014662fc

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Theorems.hex_c0.hex_fd.Thm_SquareMaximality_Dual_spanningRestrict_mono_vertices
import Theorems.hex_1e.hex_f9.Thm_SquareMaximality_Dual_wordsPrefixVertices_mono

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) {k l : ℕ} (hkl : k ≤ l) :
    wordsPrefixGraph G coord k ≤ wordsPrefixGraph G coord l := by
  classical
  exact spanningRestrict_mono_vertices G
    (wordsPrefixVertices_mono coord hkl)
end SquareMaximality.Dual
