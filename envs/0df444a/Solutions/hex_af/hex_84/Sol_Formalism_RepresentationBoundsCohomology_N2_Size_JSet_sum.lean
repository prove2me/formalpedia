-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.Size.JSet_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:53:29.586034+00:00
-- url     : https://prove2.me/submissions/433b8de0-b833-4e9e-8554-082e00d91f54

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_7f.hex_a6.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_JSet_subset
import Theorems.hex_15.hex_9f.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_sum_val_le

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
theorem _root_.solution (M h : ℕ) (jumps : Finset ℤ) (hj : ∀ a ∈ jumps, -(M : ℤ) ≤ a ∧ a ≤ h) :
    (∑ j ∈ JSet jumps M, padicValInt ℓ j) ≤
      padicValNat ℓ M.factorial + padicValNat ℓ (h + M).factorial := by
  apply sum_val_le ℓ M (h + M) (JSet jumps M)
  intro x hx
  have h1 := Finset.mem_Icc.1 (JSet_subset M h jumps hj hx)
  rw [Finset.mem_Icc]
  push_cast
  constructor <;> omega
end Formalism.RepresentationBoundsCohomology.N2.Size
