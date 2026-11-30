-- Prove2me | solution 1 for DiSubtype.trans_subset_of_subsets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:59.820615+00:00
-- url     : https://prove2.me/submissions/dda6ad95-8803-4ba2-a09a-5ca5470be034

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Theorems.hex_fc.hex_22.Thm_Dipath_trans_range


set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}
namespace DiSubtype
theorem _root_.solution  {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ₁ : range γ₁ ⊆ X₀) (hγ₂ : range γ₂ ⊆ X₀) :
    range (γ₁.trans γ₂) ⊆ X₀ := by
  rw [Dipath.trans_range]
  exact union_subset hγ₁ hγ₂
end DiSubtype
