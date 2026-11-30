-- Prove2me | solution 1 for DirectedMap.Dihomotopy.coveredPartwise_second_hpart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:17.278158+00:00
-- url     : https://prove2.me/submissions/3cdff4fe-a06d-4a76-944f-53247072ed0e

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_f2.hex_91.Thm_DirectedMap_Dihomotopy_sph_subrectangle

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {f g : D(I, X)} {F : Dihomotopy f g} {hX : X₀ ∪ X₁ = univ} {n m : ℕ}
  (hF : coveredPartwise hX F n m.succ) :
    coveredPartwise hX (SplitDihomotopy.SecondPartHorizontallyDihomotopy F
      (Fraction.ofPos (Nat.succ_pos m.succ))) n m := by
  unfold coveredPartwise at hF
  unfold coveredPartwise
  intros i j hi hj
  cases (hF i j.succ hi (Nat.succ_lt_succ hj))
  case inl h => left; exact subset_trans (sph_subrectangle _ _) h
  case inr h => right; exact subset_trans (sph_subrectangle _ _) h
end DirectedMap.Dihomotopy
