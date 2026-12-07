-- Prove2me | solution 1 for UpperTheory.V.Ws.H5.eq_twD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:20:55.772984+00:00
-- url     : https://prove2.me/submissions/444707b4-e7cc-415d-84ea-de331a05a4a8

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.H5
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]
namespace UpperTheory.V.Ws.H5
theorem _root_.solution {D D' : GDet n A G} {γ : G →* Aˣ} (h : D.IsTwist γ D') : D' = twD D γ :=
  GDet.ext fun B _ _ y => h B y
end UpperTheory.V.Ws.H5
