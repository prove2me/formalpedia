-- Prove2me | solution 3 for Erdos274.SevenInstance.ratioN_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:18:49.417301+00:00
-- url     : https://prove2.me/submissions/40806780-9ac7-40f1-a87e-725040fdd80b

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
