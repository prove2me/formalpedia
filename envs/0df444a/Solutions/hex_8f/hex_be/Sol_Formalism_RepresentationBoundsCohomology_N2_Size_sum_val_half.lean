-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.Size.sum_val_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:29:58.434479+00:00
-- url     : https://prove2.me/submissions/b83ea7e7-8ef6-4610-a94d-b8549b9b143c

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_13.hex_a1.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_sum_range_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.Size
open Finset
variable (ℓ : ℕ) [Fact ℓ.Prime]
namespace Formalism.RepresentationBoundsCohomology.N2.Size
theorem _root_.solution (n : ℕ) (T : Finset ℤ) (hT : ∀ j ∈ T, j.natAbs ≤ n)
    (hs : (∀ j ∈ T, j < 0) ∨ (∀ j ∈ T, 0 ≤ j)) :
    (∑ j ∈ T, padicValInt ℓ j) ≤ padicValNat ℓ n.factorial := by
  have hinj : Set.InjOn Int.natAbs (T : Set ℤ) := by
    intro x hx y hy hxy
    rcases Int.natAbs_eq_natAbs_iff.1 hxy with h' | h'
    · exact h'
    · rcases hs with h | h
      · have h1 := h x hx
        have h2 := h y hy
        omega
      · have h1 := h x hx
        have h2 := h y hy
        omega
  calc ∑ j ∈ T, padicValInt ℓ j = ∑ j ∈ T, padicValNat ℓ j.natAbs := rfl
    _ = ∑ k ∈ T.image Int.natAbs, padicValNat ℓ k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ range (n + 1), padicValNat ℓ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
          rw [Finset.mem_range]
          have := hT j hj
          omega
        · intro _ _ _
          exact Nat.zero_le _
    _ = padicValNat ℓ n.factorial := sum_range_val ℓ n
end Formalism.RepresentationBoundsCohomology.N2.Size
