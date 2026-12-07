-- Prove2me | solution 2 for PebblingLean.Hypercube.card_centerSample
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:57.615764+00:00
-- url     : https://prove2.me/submissions/cf1bf95f-1fff-4327-8aea-d706eb48bfbf

module
public import Definitions.hex_77.hex_2b.Def_LeanPool_PebblingLean_Concentration
public import Definitions.hex_c7.hex_2e.Def_LeanPool_PebblingLean_UpperBoundDelivery
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_de.hex_b6.Def_LeanPool_PebblingLean_UpperBoundProbability
set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open Pebbling
open FiniteProbability
theorem solution (n N : ℕ) :
    Fintype.card (CenterSample n N) = (2 ^ n) ^ N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
