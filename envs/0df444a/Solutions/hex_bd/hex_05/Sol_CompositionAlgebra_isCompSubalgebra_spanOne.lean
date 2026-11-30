-- Prove2me | solution 1 for CompositionAlgebra.isCompSubalgebra_spanOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:51.984279+00:00
-- url     : https://prove2.me/submissions/445ee3d6-55cf-48eb-8b5c-02ecb5b5dfa1

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_32.hex_a3.Thm_CompositionAlgebra_cstar_smul
attribute [local simp] CompositionAlgebra.cstar_one



set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
omit [FiniteDimensional ℝ C]
namespace CompositionAlgebra
theorem _root_.solution : IsCompSubalgebra (Submodule.span ℝ {(1 : C)}) where
  one_mem := Submodule.mem_span_singleton_self _
  mul_mem := by
    rintro a ha b hb
    rw [Submodule.mem_span_singleton] at ha hb ⊢
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]⟩
  cstar_mem := by
    rintro a ha
    rw [Submodule.mem_span_singleton] at ha ⊢
    obtain ⟨r, rfl⟩ := ha
    exact ⟨r, by rw [cstar_smul, cstar_one]⟩
end CompositionAlgebra
