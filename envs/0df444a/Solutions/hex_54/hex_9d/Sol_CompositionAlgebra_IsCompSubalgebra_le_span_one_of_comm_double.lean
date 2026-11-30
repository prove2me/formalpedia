-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.le_span_one_of_comm_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:19:51.882137+00:00
-- url     : https://prove2.me/submissions/07c86d6f-da22-4ca8-86a6-eb7a091e567b

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_b4.hex_2e.Thm_CompositionAlgebra_mulRight_injective
import Theorems.hex_2a.hex_f5.Thm_CompositionAlgebra_mem_double_of_mem
import Theorems.hex_28.hex_d0.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mem_double
import Theorems.hex_62.hex_18.Thm_CompositionAlgebra_IsCompSubalgebra_unit_comm
import Theorems.hex_ad.hex_09.Thm_CompositionAlgebra_cstar_apply
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_cstar



set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
omit [FiniteDimensional ℝ C]
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution
    (h : ∀ x ∈ double A u, ∀ y ∈ double A u, x * y = y * x) :
    A ≤ Submodule.span ℝ {(1 : C)} := by
  intro a ha
  have hcomm := h a (mem_double_of_mem ha) u (hA.unit_mem_double)
  have hub : u * a = cstar a * u := by
    have hc := hA.unit_comm hu (hA.cstar_mem ha)
    rw [cstar_cstar] at hc
    exact hc.symm
  rw [hub] at hcomm
  have hae : a = cstar a := mulRight_injective hnu hcomm
  have hline : a = (ip a 1) • (1 : C) := by
    rw [cstar_apply] at hae
    linear_combination (norm := module) (2⁻¹ : ℝ) • hae
  rw [hline]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
end CompositionAlgebra.IsCompSubalgebra
