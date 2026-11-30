-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_thirtyone_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:12.754342+00:00
-- url     : https://prove2.me/submissions/fdbe8441-f479-4450-89c3-684b1c2fcec1

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_89.hex_81.Thm_Erdos274_PrimeOrder_primesBelow_thirtyone
public import Theorems.hex_b9.hex_9b.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_two
public import Theorems.hex_e7.hex_19.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_three
public import Theorems.hex_a6.hex_84.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_five
public import Theorems.hex_19.hex_a9.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_seven
public import Theorems.hex_64.hex_33.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_eleven
public import Theorems.hex_c5.hex_73.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_thirteen
public import Theorems.hex_d2.hex_0c.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_seventeen
public import Theorems.hex_e4.hex_54.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_nineteen
public import Theorems.hex_dd.hex_4f.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_twentythree
public import Theorems.hex_53.hex_c3.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_twentynine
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
theorem _root_.solution : sOrd 31 ≤ 1 / 32 + 1 / 125 + 1 / 7000 := by
  simp only [sOrd_def, primesBelow_thirtyone]
  norm_num [ordMod_thirtyone_two, ordMod_thirtyone_three, ordMod_thirtyone_five,
    ordMod_thirtyone_seven, ordMod_thirtyone_eleven, ordMod_thirtyone_thirteen,
    ordMod_thirtyone_seventeen, ordMod_thirtyone_nineteen,
    ordMod_thirtyone_twentythree, ordMod_thirtyone_twentynine]
end Erdos274.PrimeOrder
