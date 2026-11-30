-- Prove2me | solution 1 for RhoMin.reach
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:09:04.106006+00:00
-- url     : https://prove2.me/submissions/f1e8c13a-e312-4a19-8e18-089ddcbe8b91

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_d1.hex_02.Thm_RhoMin_claimA
import Theorems.hex_09.hex_68.Thm_RhoMin_claimB
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open RhoMin
variable {n : ℕ}

theorem solution (σ : Equiv.Perm (Fin n)) (o : Fin n) (ho : o.val = 0) (t : Fin n) (ht : t ≠ o) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by
  have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext (by rw [h, ho]))
  obtain ⟨M, hM⟩ := claimB σ ht0
  exact claimA σ t o ho ht M hM
