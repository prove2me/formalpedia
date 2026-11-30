-- Prove2me | solution 1 for Nikodym.Scaffold.D_dvd_D
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:43:52.996821+00:00
-- url     : https://prove2.me/submissions/3cc0a68e-0725-45dd-ae4e-3bb585fdd3e4

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff


attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (Q : Fin k → ℕ) {i j : Fin k} (hij : i ≤ j) : D Q i ∣ D Q j := by
  unfold D
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact lt_of_lt_of_le hl hij
end Nikodym.Scaffold
