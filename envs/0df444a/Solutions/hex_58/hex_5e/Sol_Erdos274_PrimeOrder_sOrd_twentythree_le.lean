-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_twentythree_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:40.561924+00:00
-- url     : https://prove2.me/submissions/cf79d393-e2b6-4413-a0ed-33a086b5071e

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_1b.hex_5f.Thm_Erdos274_PrimeOrder_primesBelow_twentythree
public import Theorems.hex_1e.hex_bb.Thm_Erdos274_PrimeOrder_ordMod_twentythree_two
public import Theorems.hex_d1.hex_a8.Thm_Erdos274_PrimeOrder_ordMod_twentythree_three
public import Theorems.hex_22.hex_3e.Thm_Erdos274_PrimeOrder_ordMod_twentythree_five
public import Theorems.hex_1f.hex_7f.Thm_Erdos274_PrimeOrder_ordMod_twentythree_seven
public import Theorems.hex_0e.hex_fd.Thm_Erdos274_PrimeOrder_ordMod_twentythree_eleven
public import Theorems.hex_cb.hex_ee.Thm_Erdos274_PrimeOrder_ordMod_twentythree_thirteen
public import Theorems.hex_43.hex_d6.Thm_Erdos274_PrimeOrder_ordMod_twentythree_seventeen
public import Theorems.hex_bc.hex_8c.Thm_Erdos274_PrimeOrder_ordMod_twentythree_nineteen
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : sOrd 23 ≤ 1 / 2000 := by
  simp only [sOrd_def, primesBelow_twentythree]
  norm_num [ordMod_twentythree_two, ordMod_twentythree_three, ordMod_twentythree_five,
    ordMod_twentythree_seven, ordMod_twentythree_eleven, ordMod_twentythree_thirteen,
    ordMod_twentythree_seventeen, ordMod_twentythree_nineteen]
end Erdos274.PrimeOrder
