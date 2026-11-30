-- Prove2me | solution 1 for DirectedVanKampen.directed_van_kampen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T09:00:25.725737+00:00
-- url     : https://prove2.me/submissions/ca69ec77-08ce-4b0b-b815-e4d396e6918c

import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_0c.hex_75.Def_Lean4_path_descent_helpers
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
import Definitions.hex_bd.hex_a8.Def_Lean4_directed_van_kampen
import Theorems.hex_a6.hex_c6.Thm_DirectedVanKampen_PushoutFunctor_functor_comp_left
import Theorems.hex_56.hex_e0.Thm_DirectedVanKampen_PushoutFunctor_functor_comp_right
import Theorems.hex_cf.hex_3c.Thm_DirectedVanKampen_PushoutFunctor_functor_uniq
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_9c.hex_5e.Thm_PushoutAlternative_isPushout_alternative


set_option autoImplicit true
universe u v
open Set
open scoped unitInterval Classical FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid
noncomputable section
open DirectedVanKampen
open FundamentalCategory DiSubtype CategoryTheory
variable {X : dTopCat.{u}} {X₁ X₂ : Set X}
variable (hX : X₁ ∪ X₂ = Set.univ)
variable (X₁_open : IsOpen X₁) (X₂_open : IsOpen X₂)
local notation "i₁" => dTopCat.DirectedSubsetHom $ Set.inter_subset_left
local notation "i₂" => dTopCat.DirectedSubsetHom $ Set.inter_subset_right
local notation "j₁" => dTopCat.DirectedSubtypeHom X₁
local notation "j₂" => dTopCat.DirectedSubtypeHom X₂
namespace DirectedVanKampen
theorem _root_.solution (X₁_open : IsOpen X₁) (X₂_open : IsOpen X₂) (hX : X₁ ∪ X₂ = Set.univ) :
    IsPushout (dπₘ i₁) (dπₘ i₂) (dπₘ j₁) (dπₘ j₂) := by
  apply PushoutAlternative.isPushout_alternative
  · rw [←Functor.map_comp]
    rw [←Functor.map_comp]
    exact congr_arg dπₘ rfl
  intros C F₁ F₂ h_comm
  use (PushoutFunctor.Functor hX X₁_open X₂_open h_comm)
  constructor
  constructor
  · apply PushoutFunctor.functor_comp_left
  · apply PushoutFunctor.functor_comp_right
  · rintro F' ⟨h₁, h₂⟩
    exact PushoutFunctor.functor_uniq hX X₁_open X₂_open h_comm F' h₁ h₂
end DirectedVanKampen
