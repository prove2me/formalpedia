-- Prove2me | solution 2 for PebblingLean.Hypercube.dist_eq_card_diffSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:43.983548+00:00
-- url     : https://prove2.me/submissions/63242995-4299-4e66-92e6-588768d531cf

module
public import Definitions.hex_5f.hex_8a.Def_LeanPool_PebblingLean_Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_00.hex_6f.Def_LeanPool_PebblingLean_Hypercube
set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
theorem solution {n : ℕ} (x y : HypercubeVertex n) :
    dist x y = (diffSet x y).card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
