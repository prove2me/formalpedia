-- Prove2me | solution 1 for Dipath.Dihomotopy.covered_left_of_covered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:21.288693+00:00
-- url     : https://prove2.me/submissions/4b83de3a-88f9-4ce7-a163-c914c3b73cb7

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_ca.hex_9d.Thm_Dipath_Dihomotopy_range_left_subset

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}
namespace Dipath.Dihomotopy
theorem _root_.solution {F : Dihomotopy γ₁ γ₂} {hX : X₀ ∪ X₁ = univ} (hF : covered hX F) :
    Dipath.covered hX γ₁ :=
  Or.elim hF
    (fun hF => Or.inl (subset_trans (range_left_subset F) hF))
    (fun hF => Or.inr (subset_trans (range_left_subset F) hF))
end Dipath.Dihomotopy
