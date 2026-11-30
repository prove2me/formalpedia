-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_twentythree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:09.85147+00:00
-- url     : https://prove2.me/submissions/5356ea0d-c931-401c-94b0-f912ee9d6151

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_05.hex_26.Thm_Erdos274_PrimeOrder_piBelow_def
public import Theorems.hex_1b.hex_5f.Thm_Erdos274_PrimeOrder_primesBelow_twentythree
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
theorem _root_.solution : piBelow 23 = 323323 / 55296 := by
  simp only [piBelow_def, primesBelow_twentythree, mertensProd]
  norm_num
end Erdos274.PrimeOrder
