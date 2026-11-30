-- Prove2me | solution 1 for DirectedMap.Dihomotopy.spv_subrectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:13.294125+00:00
-- url     : https://prove2.me/submissions/bbb0045c-763b-4191-9902-c5ce4f52d600

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_9d.hex_7f.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__4442c76220c9
import Theorems.hex_4f.hex_a9.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__2ec92fe27907
import Theorems.hex_38.hex_b3.Thm_SplitDihomotopy_spv_apply


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {x y : X} {γ₁ γ₂ : Dipath x y} {F : Dipath.Dihomotopy γ₁ γ₂} {n m i j : ℕ}
  (hi : i < n.succ) (hj : j < m.succ) :
    (SplitDihomotopy.SecondPartVerticallyDihomotopy F (Fraction.ofPos (Nat.succ_pos n.succ))).toDihomotopy ''
    (UnitSubrectangle hi hj) ⊆ F '' (UnitSubrectangle (Nat.succ_lt_succ hi) hj) := by
  rintro z ⟨⟨t₀, t₁⟩, ⟨tI, ht⟩⟩
  have : ((SplitDihomotopy.SecondPartVerticallyDihomotopy F _).toDihomotopy) (t₀, t₁) =
          (SplitDihomotopy.SecondPartVerticallyDihomotopy F (Fraction.ofPos (Nat.succ_pos n.succ))) (t₀, t₁) := rfl
  rw [this, SplitDihomotopy.spv_apply] at ht
  show ∃ a, a ∈ UnitSubrectangle _ hj ∧ F a = z
  refine' ⟨_, _, ht⟩
  constructor
  constructor
  · exact spv_aux₁ hi tI.1.1
  · exact spv_aux₂ hi tI.1.2
  · exact tI.2
end DirectedMap.Dihomotopy
