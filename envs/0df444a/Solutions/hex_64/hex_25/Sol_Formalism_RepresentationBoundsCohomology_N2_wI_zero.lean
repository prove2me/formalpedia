-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.wI_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:29:06.880943+00:00
-- url     : https://prove2.me/submissions/49ec3934-3c4f-4d24-b08f-4d422998484f

import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds
import Definitions.hex_0e.hex_9e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
variable {A : Type} [CommRing A]
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution (L Q : A) (W : ℕ) (z : A) : z ∈ wI L Q W 0 := by
  have h1 : (1 : A) ∈ wI L Q W 0 := Ideal.subset_span ⟨0, 0, Nat.zero_le _, by simp⟩
  simpa using Ideal.mul_mem_left _ z h1
end Formalism.RepresentationBoundsCohomology.N2
