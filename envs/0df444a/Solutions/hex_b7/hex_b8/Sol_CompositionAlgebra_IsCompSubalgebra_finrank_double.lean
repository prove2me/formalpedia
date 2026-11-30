-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.finrank_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:50.194818+00:00
-- url     : https://prove2.me/submissions/e2319f9e-b1d7-47f5-9f7b-8f77a5c997d2

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_b4.hex_2e.Thm_CompositionAlgebra_mulRight_injective
import Theorems.hex_d2.hex_28.Thm_CompositionAlgebra_IsCompSubalgebra_ip_mul_unit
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
import Theorems.hex_75.hex_4b.Thm_CompositionAlgebra_nf_eq_zero_iff
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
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
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
omit [Nontrivial C]
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution : Module.finrank ℝ (double A u) = 2 * Module.finrank ℝ A := by
  have hinj := mulRight_injective hnu
  have hmapdim : Module.finrank ℝ (A.map (mulRightL u)) = Module.finrank ℝ A :=
    ((Submodule.equivMapOfInjective (mulRightL u) hinj A).finrank_eq).symm
  have hinf : A ⊓ A.map (mulRightL u) = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨hxA, b, hb, hbx⟩ := hx
    have h0 : ip (b * u) x = 0 := hA.ip_mul_unit hu hb hxA
    rw [mulRightL_apply] at hbx
    rw [hbx] at h0
    have hnx : nf x = 0 := h0
    simpa using nf_eq_zero_iff.mp hnx
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (A.map (mulRightL u))
  rw [hinf, hmapdim] at hsum
  simp only [finrank_bot] at hsum
  show Module.finrank ℝ (A ⊔ A.map (mulRightL u) : Submodule ℝ C) = 2 * Module.finrank ℝ A
  omega
end CompositionAlgebra.IsCompSubalgebra
