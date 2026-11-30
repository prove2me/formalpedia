-- Prove2me | solution 1 for DirectedMap.Dihomotopy.fpv_subrectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:53.976495+00:00
-- url     : https://prove2.me/submissions/6b78ae24-1e16-4294-bde5-cc94f8ee297a

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_df.hex_b9.Thm_Fraction_eq_zero
import Theorems.hex_21.hex_06.Thm_SplitDihomotopy_fpv_apply


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {x y : X} {γ₁ γ₂ : Dipath x y} {F : Dipath.Dihomotopy γ₁ γ₂} {n m j : ℕ} (hj : j < m.succ) :
    (SplitDihomotopy.FirstPartVerticallyDihomotopy F (Fraction.ofPos (Nat.succ_pos n.succ))).toDihomotopy ''
    (UnitSubrectangle zero_lt_one hj) ⊆ F '' (UnitSubrectangle (Nat.zero_lt_succ n.succ) hj) := by
  rintro z ⟨⟨t₀, t₁⟩, ⟨tI, ht⟩⟩
  have : ((SplitDihomotopy.FirstPartVerticallyDihomotopy F _).toDihomotopy) (t₀, t₁) =
    (SplitDihomotopy.FirstPartVerticallyDihomotopy F (Fraction.ofPos (Nat.succ_pos n.succ))) (t₀, t₁) := rfl
  rw [this, SplitDihomotopy.fpv_apply] at ht
  show ∃ a, a ∈ UnitSubrectangle _ hj ∧ F a = z
  refine' ⟨_, _, ht⟩
  constructor
  constructor
  · rw [Fraction.eq_zero]
    unit_interval
  · exact unitInterval.mul_le_left
  · exact tI.2
end DirectedMap.Dihomotopy
