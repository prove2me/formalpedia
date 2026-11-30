-- Prove2me | solution 1 for Nikodym.Scaffold.D_radix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:46:47.632621+00:00
-- url     : https://prove2.me/submissions/4b815977-7a72-4cae-afd4-802f9b8e532e

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
import Theorems.hex_be.hex_7e.Thm_Nikodym_Params_D_one
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_15.hex_62.Thm_Nikodym_Scaffold_D_eq_prod_Iio
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
attribute [local simp] Nikodym.Params.D_one
attribute [local simp] Nikodym.Params.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff


attribute [local simp] Nikodym.Scaffold.radix_apply

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (i : Fin k) : D (radix n q k) i = Params.D n q (i.val + 1) := by
  rw [D_eq_prod_Iio, Params.D, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [radix_apply, Fin.valEmbedding_apply, add_comm]
end Nikodym.Scaffold
