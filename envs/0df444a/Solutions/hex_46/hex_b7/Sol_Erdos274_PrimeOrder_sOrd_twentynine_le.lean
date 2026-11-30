-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_twentynine_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:19:16.057505+00:00
-- url     : https://prove2.me/submissions/27a443ed-b2b5-4662-a4f0-c34eefb21345

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_97.hex_87.Thm_Erdos274_PrimeOrder_primesBelow_twentynine
public import Theorems.hex_49.hex_c1.Thm_Erdos274_PrimeOrder_ordMod_twentynine_two
public import Theorems.hex_65.hex_5f.Thm_Erdos274_PrimeOrder_ordMod_twentynine_three
public import Theorems.hex_6c.hex_3a.Thm_Erdos274_PrimeOrder_ordMod_twentynine_five
public import Theorems.hex_ad.hex_70.Thm_Erdos274_PrimeOrder_ordMod_twentynine_seven
public import Theorems.hex_cd.hex_d7.Thm_Erdos274_PrimeOrder_ordMod_twentynine_eleven
public import Theorems.hex_66.hex_b4.Thm_Erdos274_PrimeOrder_ordMod_twentynine_thirteen
public import Theorems.hex_60.hex_ba.Thm_Erdos274_PrimeOrder_ordMod_twentynine_seventeen
public import Theorems.hex_59.hex_aa.Thm_Erdos274_PrimeOrder_ordMod_twentynine_nineteen
public import Theorems.hex_1e.hex_87.Thm_Erdos274_PrimeOrder_ordMod_twentynine_twentythree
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
theorem _root_.solution : sOrd 29 ≤ 1 / 70000 := by
  simp only [sOrd_def, primesBelow_twentynine]
  norm_num [ordMod_twentynine_two, ordMod_twentynine_three, ordMod_twentynine_five,
    ordMod_twentynine_seven, ordMod_twentynine_eleven, ordMod_twentynine_thirteen,
    ordMod_twentynine_seventeen, ordMod_twentynine_nineteen,
    ordMod_twentynine_twentythree]
end Erdos274.PrimeOrder
