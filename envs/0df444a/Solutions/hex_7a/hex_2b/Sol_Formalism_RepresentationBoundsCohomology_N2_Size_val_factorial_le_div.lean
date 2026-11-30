-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.Size.val_factorial_le_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:53.388369+00:00
-- url     : https://prove2.me/submissions/551638e9-2b4e-4f61-9674-bcaf98d0f45d

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_bd.hex_22.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_legendre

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
theorem _root_.solution (n : ℕ) :
    (padicValNat ℓ n.factorial : ℝ) ≤ (n : ℝ) / ((ℓ : ℝ) - 1) := by
  have h2 := (Fact.out : ℓ.Prime).two_le
  have hpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
    linarith
  rw [le_div_iff₀ hpos]
  have h := legendre ℓ n
  have hc : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h' : (((ℓ - 1) * padicValNat ℓ n.factorial : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_mul] at h'
  rw [hc] at h'
  linarith
end Formalism.RepresentationBoundsCohomology.N2.Size
