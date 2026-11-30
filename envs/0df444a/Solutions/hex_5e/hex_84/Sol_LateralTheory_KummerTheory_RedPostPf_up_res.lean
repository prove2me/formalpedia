-- Prove2me | solution 1 for LateralTheory.KummerTheory.RedPostPf.up_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:11.866922+00:00
-- url     : https://prove2.me/submissions/2a589fff-1dcd-4c86-b1d6-fb0a006378c9

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_65.hex_9b.Def_Development_EtaleCohomology_KummerTheory_RedPostPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedPostPf
open LateralTheory.KummerTheory.BockCut
variable {S R : Type} [CommRing S] [CommRing R]
namespace LateralTheory.KummerTheory.RedPostPf
theorem _root_.solution {F : Shv S} (φ : R →+* S) {V U : Scheme.{0}} (g : V ⟶ U) (a : Sec ((restr φ).obj F) U) :
    Sec.res g (up φ a) = up φ (Sec.res g a) := rfl
end LateralTheory.KummerTheory.RedPostPf
