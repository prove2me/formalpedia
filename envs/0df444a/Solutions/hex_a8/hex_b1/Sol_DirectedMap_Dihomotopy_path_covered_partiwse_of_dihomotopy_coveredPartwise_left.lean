-- Prove2me | solution 1 for DirectedMap.Dihomotopy.path_covered_partiwse_of_dihomotopy_coveredPartwise_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:04.03067+00:00
-- url     : https://prove2.me/submissions/39e22417-9e1e-4313-9e8c-caac39223201

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_83.hex_8b.Thm_DirectedMap_Dihomotopy_left_path_image_interval_subset_of_dihomotopy_subset
import Theorems.hex_48.hex_a5.Thm_Dipath_covered_partwise_covered_partwise_of_covered_by_intervals


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {F : Dihomotopy f g} {hX : X₀ ∪ X₁ = univ}
  {n m : ℕ} (hF : coveredPartwise hX F n m) :
    Dipath.covered_partwise hX (Dipath.of_directedMap f) m := by
  apply Dipath.covered_partwise.covered_partwise_of_covered_by_intervals
  intros i hi
  cases hF 0 i (Nat.succ_pos n) hi
  case inl h =>
    left
    exact subset_trans (left_path_image_interval_subset_of_dihomotopy_subset F n hi) h
  case inr h =>
    right
    exact subset_trans (left_path_image_interval_subset_of_dihomotopy_subset F n hi) h
end DirectedMap.Dihomotopy
