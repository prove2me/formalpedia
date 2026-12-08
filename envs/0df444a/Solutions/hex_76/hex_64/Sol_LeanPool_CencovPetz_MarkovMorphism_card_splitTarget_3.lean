-- Prove2me | solution 3 for LeanPool.CencovPetz.MarkovMorphism.card_splitTarget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:57.535516+00:00
-- url     : https://prove2.me/submissions/240a047d-c3f2-41a3-bdb8-c90ae0193974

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
