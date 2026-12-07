-- Prove2me | solution 2 for DeciSigma1.Holes.Fresh.contextAnchors_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:46:49.315577+00:00
-- url     : https://prove2.me/submissions/b7f3d5d8-dcc6-496b-9dbd-b683e90b3868

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Mathlib.Order.Nat
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Definitions.hex_60.hex_2d.Def_LeanPool_DeciSigma1_Holes_Fresh_Hierarchy
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} {k : ℕ}
variable [DecidableEq α]
variable (W : Fin k → List α)
theorem solution (t : ℕ) (u : List α) :
    contextAnchors W (t + 1) u = (level W (t + 1)).markerEndCuts u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
