-- Prove2me | solution 1 for CompositionAlgebra.exists_unit_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:07.578731+00:00
-- url     : https://prove2.me/submissions/920be6a4-13bf-4c10-9d43-0b4e4f7ff177

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_5a.hex_3d.Thm_CompositionAlgebra_nf_pos
import Theorems.hex_f7.hex_9e.Thm_CompositionAlgebra_nf_smul
attribute [local simp] CompositionAlgebra.cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.nf_neg



set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
omit [Nontrivial C]
namespace CompositionAlgebra
theorem _root_.solution {A : Submodule ℝ C} (hA : A ≠ ⊤) :
    ∃ u : C, (∀ a ∈ A, ip u a = 0) ∧ nf u = 1 := by
  have hrk : Module.finrank ℝ (LinearMap.ker (toDualOn A)) ≠ 0 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (toDualOn A)
    have h2 : Module.finrank ℝ (LinearMap.range (toDualOn A)) ≤ Module.finrank ℝ (A →ₗ[ℝ] ℝ) :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ (A →ₗ[ℝ] ℝ) = Module.finrank ℝ A := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    have h4 : Module.finrank ℝ A < Module.finrank ℝ C := Submodule.finrank_lt hA
    omega
  have hne : LinearMap.ker (toDualOn A) ≠ ⊥ := by
    intro h; rw [h] at hrk; simp at hrk
  obtain ⟨v, hvmem, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hne
  have hvperp : ∀ a ∈ A, ip v a = 0 := by
    intro a ha
    have : toDualOn A v = 0 := hvmem
    have := congrArg (fun f => f ⟨a, ha⟩) this
    simpa [toDualOn, ip] using this
  have hpos : 0 < nf v := nf_pos hv0
  refine ⟨(Real.sqrt (nf v))⁻¹ • v, fun a ha => by simp [hvperp a ha], ?_⟩
  rw [nf_smul, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
  field_simp
end CompositionAlgebra
