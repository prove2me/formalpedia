-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_nineteen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:58.577933+00:00
-- url     : https://prove2.me/submissions/290abdf8-a40b-4ff7-9c0b-10c607f9bc96

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_3f.hex_84.Thm_Erdos274_PrimeOrder_primesBelow_nineteen
public import Theorems.hex_e5.hex_65.Thm_Erdos274_PrimeOrder_ordMod_nineteen_two
public import Theorems.hex_50.hex_64.Thm_Erdos274_PrimeOrder_ordMod_nineteen_three
public import Theorems.hex_e2.hex_b0.Thm_Erdos274_PrimeOrder_ordMod_nineteen_five
public import Theorems.hex_7e.hex_f1.Thm_Erdos274_PrimeOrder_ordMod_nineteen_seven
public import Theorems.hex_3a.hex_2b.Thm_Erdos274_PrimeOrder_ordMod_nineteen_eleven
public import Theorems.hex_9c.hex_04.Thm_Erdos274_PrimeOrder_ordMod_nineteen_thirteen
public import Theorems.hex_d9.hex_96.Thm_Erdos274_PrimeOrder_ordMod_nineteen_seventeen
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
theorem _root_.solution : sOrd 19 ≤ 1 / 270 := by
  simp only [sOrd_def, primesBelow_nineteen]
  norm_num [ordMod_nineteen_two, ordMod_nineteen_three, ordMod_nineteen_five,
    ordMod_nineteen_seven, ordMod_nineteen_eleven, ordMod_nineteen_thirteen,
    ordMod_nineteen_seventeen]
end Erdos274.PrimeOrder
