-- Prove2me | solution 2 for LeanPool.CencovPetz.uniformDistribution_sum_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:06.202267+00:00
-- url     : https://prove2.me/submissions/98523975-c7d6-4429-a90c-1212323cfbe1

module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Definitions.hex_16.hex_4e.Def_LeanPool_CencovPetz_Uniform
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
universe u
theorem solution {α : Type u} [Fintype α] [Nonempty α] :
    (∑ a : α, uniformDistribution (α := α) a) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
