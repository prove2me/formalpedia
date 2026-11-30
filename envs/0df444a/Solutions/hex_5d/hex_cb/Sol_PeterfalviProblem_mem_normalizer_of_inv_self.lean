-- Prove2me | solution 1 for PeterfalviProblem.mem_normalizer_of_inv_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:22.119245+00:00
-- url     : https://prove2.me/submissions/8e0e115f-5a95-47c2-8d81-ea8049f1b619

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_86.hex_bd.Thm_PeterfalviProblem_mem_normalizer_of_conj_mem

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
namespace PeterfalviProblem
theorem _root_.solution {G : Type*} [Group G] {H : Subgroup G} {x : G} (hx : x⁻¹ = x)
    (h : ∀ n ∈ H, x * n * x⁻¹ ∈ H) : x ∈ Subgroup.normalizer (H : Set G) := by
  refine mem_normalizer_of_conj_mem h fun n hn => ?_
  rw [hx]
  have := h n hn
  rwa [hx] at this
end PeterfalviProblem
