-- Prove2me | solution 2 for Erdos274.SevenInstance.ratioN_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:21.705048+00:00
-- url     : https://prove2.me/submissions/46c44d3a-b17c-4aca-811a-b337bfe1a7cb

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal
theorem solution (k : Fin 4) : (ratioN q k : ℝ) = (q k : ℝ)⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
