-- Prove2me | solution 1 for DirectedMap.Dihomotopy.fph_subrectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:08.771134+00:00
-- url     : https://prove2.me/submissions/793c7ebe-b658-47f1-96a0-c8f4d9c1a999

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_df.hex_b9.Thm_Fraction_eq_zero
import Theorems.hex_f0.hex_71.Thm_SplitDihomotopy_fph_apply


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {f g : D(I, X)} {F : Dihomotopy f g} {n m i : ℕ} (hi : i < n.succ) :
    (SplitDihomotopy.FirstPartHorizontallyDihomotopy F (Fraction.ofPos (Nat.succ_pos m.succ))) ''
      (UnitSubrectangle hi zero_lt_one) ⊆ F '' (UnitSubrectangle hi (Nat.succ_pos m.succ)) := by
  rintro z ⟨⟨t₀, t₁⟩, ⟨tI, ht⟩⟩
  rw [SplitDihomotopy.fph_apply] at ht
  show ∃ a, a ∈ UnitSubrectangle hi _ ∧ F a = z
  refine' ⟨_, _, ht⟩
  constructor
  · exact tI.1
  · constructor
    · rw [Fraction.eq_zero]
      unit_interval
    · exact unitInterval.mul_le_left
end DirectedMap.Dihomotopy
