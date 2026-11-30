-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.length_marker_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:17:12.049819+00:00
-- url     : https://prove2.me/submissions/754c3099-1afb-4d19-9397-0567155cf201

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Mathlib.Order.Nat
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Definitions.hex_60.hex_2d.Def_LeanPool_DeciSigma1_Holes_Fresh_Hierarchy
public import Theorems.hex_bc.hex_ed.Thm_DeciSigma1_Holes_Fresh_mem_active_one
public import Theorems.hex_6d.hex_9d.Thm_DeciSigma1_Holes_Fresh_marker_one
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc


attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_one

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} {k : ℕ}
variable [DecidableEq α]
variable {W : Fin k → List α}
namespace DeciSigma1.Holes.Fresh
theorem _root_.solution {l : Fin k} (hl : l ∈ active W 1) : (marker W 1 l).length = 1 := by
  have := List.length_pos_iff.mpr ((mem_active_one W).mp hl)
  rw [marker_one, List.length_drop]; omega
end DeciSigma1.Holes.Fresh
