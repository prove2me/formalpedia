-- Prove2me | solution 2 for LeanPool.CencovPetz.MarkovMorphism.card_splitTarget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:31.591982+00:00
-- url     : https://prove2.me/submissions/c8368941-9cc5-48b2-b6fa-1d0e018eec82

module
public import Definitions.hex_3a.hex_76.Def_LeanPool_CencovPetz_SplittingUniform
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_87.hex_37.Def_LeanPool_CencovPetz_RationalPoint
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
universe u
open LeanPool.CencovPetz.MarkovMorphism
variable {α : Type u} [Fintype α]
theorem solution (m : α → ℕ) :
    Fintype.card (SplitTarget (α := α) m) = ∑ a : α, m a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
