-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_seventeen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:27.83654+00:00
-- url     : https://prove2.me/submissions/5309141e-bd38-4222-b875-4e36afdecd5f

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_71.hex_d5.Thm_Erdos274_PrimeOrder_primesBelow_seventeen
public import Theorems.hex_66.hex_04.Thm_Erdos274_PrimeOrder_ordMod_seventeen_two
public import Theorems.hex_73.hex_f4.Thm_Erdos274_PrimeOrder_ordMod_seventeen_three
public import Theorems.hex_69.hex_cc.Thm_Erdos274_PrimeOrder_ordMod_seventeen_five
public import Theorems.hex_e9.hex_1f.Thm_Erdos274_PrimeOrder_ordMod_seventeen_seven
public import Theorems.hex_a7.hex_d8.Thm_Erdos274_PrimeOrder_ordMod_seventeen_eleven
public import Theorems.hex_fd.hex_ca.Thm_Erdos274_PrimeOrder_ordMod_seventeen_thirteen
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
theorem _root_.solution : sOrd 17 ≤ 1 / 250 := by
  simp only [sOrd_def, primesBelow_seventeen]
  norm_num [ordMod_seventeen_two, ordMod_seventeen_three, ordMod_seventeen_five,
    ordMod_seventeen_seven, ordMod_seventeen_eleven, ordMod_seventeen_thirteen]
end Erdos274.PrimeOrder
