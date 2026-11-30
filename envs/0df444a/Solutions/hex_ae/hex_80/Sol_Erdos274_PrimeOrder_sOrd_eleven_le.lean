-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_eleven_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:16:29.938247+00:00
-- url     : https://prove2.me/submissions/02f5b497-6863-4acf-8883-ce1f5c42304b

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_40.hex_c5.Thm_Erdos274_PrimeOrder_primesBelow_eleven
public import Theorems.hex_bd.hex_f1.Thm_Erdos274_PrimeOrder_ordMod_eleven_two
public import Theorems.hex_4d.hex_f4.Thm_Erdos274_PrimeOrder_ordMod_eleven_three
public import Theorems.hex_42.hex_33.Thm_Erdos274_PrimeOrder_ordMod_eleven_five
public import Theorems.hex_af.hex_a3.Thm_Erdos274_PrimeOrder_ordMod_eleven_seven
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
theorem _root_.solution : sOrd 11 ≤ 1 / 180 := by
  simp only [sOrd_def, primesBelow_eleven]
  norm_num [ordMod_eleven_two, ordMod_eleven_three, ordMod_eleven_five,
    ordMod_eleven_seven]
end Erdos274.PrimeOrder
