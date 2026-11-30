-- Prove2me | solution 1 for SZ.tree_isRun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T03:01:03.064511+00:00
-- url     : https://prove2.me/submissions/05bd31cc-ed6c-4c73-bea7-6914dd504149

import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Continuum
import Definitions.hex_cf.hex_c5.Def_SZ_CoverTree
import Theorems.hex_84.hex_99.Thm_SZ_node_st_eq_runState
import Theorems.hex_6d.hex_d5.Thm_SZ_nodeDigit_adm
import Theorems.hex_fa.hex_11.Thm_SZ_tree_val_mem

set_option autoImplicit false
open SZ
open Filter Topology
namespace SZ
theorem _root_.solution (β : ℕ → Bool) : IsRun (-12, 9) (treeDigit β) := by
  intro k
  rw [← node_st_eq_runState]
  exact nodeDigit_adm β (node β k) (tree_val_mem β k).1 (tree_val_mem β k).2
end SZ
