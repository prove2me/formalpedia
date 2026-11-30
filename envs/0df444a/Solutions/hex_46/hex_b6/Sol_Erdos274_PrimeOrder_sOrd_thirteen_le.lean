-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_thirteen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:03.284825+00:00
-- url     : https://prove2.me/submissions/e7c21a54-7428-49b1-9eea-804850bbc62f

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_f2.hex_5d.Thm_Erdos274_PrimeOrder_primesBelow_thirteen
public import Theorems.hex_03.hex_09.Thm_Erdos274_PrimeOrder_ordMod_thirteen_two
public import Theorems.hex_94.hex_b4.Thm_Erdos274_PrimeOrder_ordMod_thirteen_three
public import Theorems.hex_32.hex_73.Thm_Erdos274_PrimeOrder_ordMod_thirteen_five
public import Theorems.hex_dc.hex_c9.Thm_Erdos274_PrimeOrder_ordMod_thirteen_seven
public import Theorems.hex_90.hex_43.Thm_Erdos274_PrimeOrder_ordMod_thirteen_eleven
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
theorem _root_.solution : sOrd 13 ≤ 389 / 10000 := by
  simp only [sOrd_def, primesBelow_thirteen]
  norm_num [ordMod_thirteen_two, ordMod_thirteen_three, ordMod_thirteen_five,
    ordMod_thirteen_seven, ordMod_thirteen_eleven]
end Erdos274.PrimeOrder
