-- Prove2me | solution 1 for PeterfalviProblem.mem_normalizer_of_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:43.905068+00:00
-- url     : https://prove2.me/submissions/dd3cee0b-7ef3-404e-9d1d-8d8e97225300

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
namespace PeterfalviProblem
theorem _root_.solution {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (h₁ : ∀ n ∈ H, x * n * x⁻¹ ∈ H) (h₂ : ∀ n ∈ H, x⁻¹ * n * x ∈ H) :
    x ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro n
  refine ⟨fun hn => h₁ n hn, fun hn => ?_⟩
  have := h₂ _ hn
  simpa [mul_assoc] using this
end PeterfalviProblem
