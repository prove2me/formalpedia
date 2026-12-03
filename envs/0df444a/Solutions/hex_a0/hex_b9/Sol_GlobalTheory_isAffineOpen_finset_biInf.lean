-- Prove2me | solution 1 for GlobalTheory.isAffineOpen_finset_biInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:36.734019+00:00
-- url     : https://prove2.me/submissions/b52fd68b-aed6-4216-8492-1114a7226a7b

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}
namespace GlobalTheory
theorem _root_.solution [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hU : ∀ i, IsAffineOpen (U i)) (s : Finset ι) (hs : s.Nonempty) :
    IsAffineOpen (⨅ i ∈ s, U i) :=
  IsAffineOpen.biInf (s : Set ι) s.finite_toSet hs fun i _ => hU i
end GlobalTheory
