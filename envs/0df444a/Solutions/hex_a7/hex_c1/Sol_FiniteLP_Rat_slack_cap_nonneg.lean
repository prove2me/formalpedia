-- Prove2me | solution 1 for FiniteLP.Rat.slack_cap_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:42:35.578911+00:00
-- url     : https://prove2.me/submissions/f0684355-319c-4ae4-b392-eaa7a474bccb

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP

set_option autoImplicit true
@[expose] public section
public section
open Finset
open FiniteLP FiniteLP.Rat
variable {I E : Type*} [Fintype I] [Fintype E]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : I → E → K} {g : I → K}
namespace FiniteLP.Rat
theorem _root_.solution (p : PrimalFeasible A) (d : DualFeasible A g) (e : E) :
    0 ≤ d.price e * (1 - ∑ i, A i e * p.weight i) :=
  mul_nonneg (d.price_nonneg e) (sub_nonneg.mpr (p.capacity e))
end FiniteLP.Rat
