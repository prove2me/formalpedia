-- Prove2me | solution 1 for LateralTheory.E.D2.RingPf.mapOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:53.744442+00:00
-- url     : https://prove2.me/submissions/8088f7fe-3140-445b-9468-eec333ef9e9e

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_24.hex_2b.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEvenCohomologyGradedCommRingOfCupRingAxioms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2
open LateralTheory.E.D2.RingPf
variable {q : ℕ} {E : Spc}
variable (hn : DivisorNaturality) (hr : DivisorRingCompatibility) [NeZero q]
include hn
namespace LateralTheory.E.D2.RingPf
theorem _root_.solution {E E' : Spc} (f : E ⟶ E') (h : Inv q E) (h' : Inv q E') (k : ℕ) (a : A q E' k) :
    mapOf hn hr f h h' (DirectSum.of (A q E') k a) = DirectSum.of (A q E) k (pull (ZMod q) f (tw q k) (2 * (k : ℤ)) a) := by
  letI := gcr hr h; letI := gcr hr h'
  exact DirectSum.toSemiring_of _ _ _ k a
end LateralTheory.E.D2.RingPf
