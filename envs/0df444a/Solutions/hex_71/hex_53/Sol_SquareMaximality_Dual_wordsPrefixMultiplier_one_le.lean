-- Prove2me | solution 1 for SquareMaximality.Dual.wordsPrefixMultiplier_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:24:03.575948+00:00
-- url     : https://prove2.me/submissions/d0dfe82c-53c7-4b80-8455-60294256ecb4

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Theorems.hex_a1.hex_40.Thm_SquareMaximality_Dual_spanningForestCount_pos
import Theorems.hex_ba.hex_93.Thm_SquareMaximality_Dual_spanningForestCount_mono
import Theorems.hex_ba.hex_a3.Thm_SquareMaximality_Dual_wordsPrefixGraph_mono

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ) :
    1 ≤ wordsPrefixMultiplier G coord k := by
  have hmono := spanningForestCount_mono
    (wordsPrefixGraph_mono G coord (Nat.le_succ k))
  have hpos : (0 : ℝ) <
      spanningForestCount (wordsPrefixGraph G coord k) := by
    exact_mod_cast spanningForestCount_pos (wordsPrefixGraph G coord k)
  rw [wordsPrefixMultiplier, one_le_div hpos]
  exact_mod_cast hmono
end SquareMaximality.Dual
