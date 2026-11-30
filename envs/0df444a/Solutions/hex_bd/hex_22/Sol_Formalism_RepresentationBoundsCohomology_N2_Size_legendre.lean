-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.Size.legendre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:15:18.056369+00:00
-- url     : https://prove2.me/submissions/c2cc0dab-38ea-4343-86d9-9b434a0f5d79

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase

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
theorem _root_.solution (n : ℕ) : (ℓ - 1) * padicValNat ℓ n.factorial ≤ n := by
  rw [sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
end Formalism.RepresentationBoundsCohomology.N2.Size
