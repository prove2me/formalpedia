-- Prove2me | solution 1 for Module.finrank_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:19:59.252126+00:00
-- url     : https://prove2.me/submissions/75ae2732-0c1c-4c59-bda7-c7eb5e24537e

import Theorems.hex_dd.hex_75.Thm_div_left_injective_u2080__p2m_b04a3545c62b
import Mathlib.LinearAlgebra.Dimension.Finite
open Module



attribute [simp] Module.finrank_zero_of_subsingleton

theorem solution {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [StrongRankCondition R] [Module.Finite R M] [IsDomain R] [IsTorsionFree R M]
    [h : Nontrivial M] :
    finrank R M ≠ 0 := finrank_pos.ne'
