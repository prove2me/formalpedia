-- Prove2me | solution 1 for Dipath.covered_partwise.has_interval_division
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:33.930966+00:00
-- url     : https://prove2.me/submissions/deae1309-e0f9-4d6d-92cf-f98d65518568

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_bf.hex_21.Thm_lebesgue_number_lemma_unit_interval
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution {X₁ X₂ : Set X} (hX : X₁ ∪ X₂ = Set.univ) (X₁_open : IsOpen X₁)
  (X₂_open : IsOpen X₂) (γ : Dipath x₀ x₁) :
    ∃ (n : ℕ), (n > 0) ∧ ∀ (i : ℕ) (_ : i < n),
      Set.Icc ((i:ℝ)/(n:ℝ)) ((i+1:ℝ)/(n:ℝ)) ⊆ γ.extend ⁻¹' X₁ ∨
      Set.Icc ((i:ℝ)/(n:ℝ)) ((i+1:ℝ)/(n:ℝ)) ⊆ γ.extend ⁻¹' X₂ := by
  set c : ℕ → Set ℝ := fun i => if i = 0 then γ.extend ⁻¹' X₁ else γ.extend ⁻¹'  X₂ with c_def
  have h₁ : ∀ i, IsOpen (c i) := by
    intro i
    rw [c_def]
    by_cases i = 0
    case pos h =>
      simp [h]
      exact (Path.continuous_extend γ.toPath).isOpen_preimage X₁ X₁_open
    case neg h =>
      simp [h]
      exact (Path.continuous_extend γ.toPath).isOpen_preimage X₂ X₂_open

  have h₂ : I ⊆ ⋃ (i : ℕ), c i := by
    intros x _
    simp [c_def]
    have : γ.extend x ∈ X₁ ∪ X₂ := hX.symm ▸ (Set.mem_univ $ γ.extend x)
    cases this
    case inl h => use 0; simp; exact h
    case inr h => use 1; simp; exact h

  rcases (lebesgue_number_lemma_unit_interval h₁ h₂) with ⟨n, n_pos, hn⟩
  use n
  constructor
  · exact n_pos
  · intros i hi
    cases (hn i hi)
    rename_i j hj
    rw [c_def] at hj
    simp at hj
    by_cases j = 0
    case pos h => left; convert hj; simp [h]
    case neg h => right; convert hj; simp [h]
end Dipath.covered_partwise
