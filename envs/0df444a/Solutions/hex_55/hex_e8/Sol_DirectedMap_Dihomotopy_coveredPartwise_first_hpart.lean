-- Prove2me | solution 1 for DirectedMap.Dihomotopy.coveredPartwise_first_hpart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:11.481141+00:00
-- url     : https://prove2.me/submissions/ca9a0e96-3ce9-4bf3-9e7c-85b7cff3a6fb

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_87.hex_e7.Thm_DirectedMap_Dihomotopy_fph_subrectangle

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
    coveredPartwise hX (SplitDihomotopy.FirstPartHorizontallyDihomotopy F
      (Fraction.ofPos (Nat.succ_pos m.succ))) n 0 := by
  unfold coveredPartwise at hF
  unfold coveredPartwise
  intros i j hi hj
  obtain ⟨rfl⟩ : j = 0 := by linarith
  cases (hF i 0 hi (Nat.succ_pos m.succ))
  case inl h => left; exact subset_trans (fph_subrectangle _) h
  case inr h => right; exact subset_trans (fph_subrectangle _) h
end DirectedMap.Dihomotopy
