-- Prove2me | solution 1 for Erdos274.Step4Criterion.piBelow_eight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:33.383505+00:00
-- url     : https://prove2.me/submissions/e5cbf84f-b429-418b-850f-0fbb71ad849f

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_05.hex_26.Thm_Erdos274_PrimeOrder_piBelow_def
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
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution : piBelow 8 = 35 / 8 := by
  rw [piBelow_def, show Nat.primesBelow 8 = ({2, 3, 5, 7} : Finset ℕ) by decide]
  simp only [mertensProd]
  norm_num
end Erdos274.Step4Criterion
