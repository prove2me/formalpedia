-- Prove2me | solution 1 for DiSubtype.subtype_reparam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:06.458133+00:00
-- url     : https://prove2.me/submissions/920ae03f-e0b3-4db3-9aa1-647ee98ccdd3

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Theorems.hex_3e.hex_0f.Thm_Dipath_range_reparam


set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}
namespace DiSubtype
theorem _root_.solution {γ : Dipath x y} (hγ : range γ ⊆ X₀) {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1):
    SubtypeDipath (γ.reparam f hf₀ hf₁) ((Dipath.range_reparam γ f hf₀ hf₁).symm ▸ hγ) =
    (SubtypeDipath γ hγ).reparam f hf₀ hf₁ :=
  rfl
end DiSubtype
