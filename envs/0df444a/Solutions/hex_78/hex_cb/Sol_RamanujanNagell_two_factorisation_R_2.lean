-- Prove2me | solution 2 for RamanujanNagell.two_factorisation_R
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:54.562481+00:00
-- url     : https://prove2.me/submissions/bae91cae-612b-4e9d-bc41-b0811f370b05

module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_67.hex_cc.Def_LeanPool_RamanujanNagell_Helpers
set_option autoImplicit true
@[expose] public section
public section
open RamanujanNagell
open QuadraticAlgebra
theorem solution : θ * (1 - θ) = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
