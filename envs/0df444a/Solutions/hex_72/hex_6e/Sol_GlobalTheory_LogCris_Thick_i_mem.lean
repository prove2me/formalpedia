-- Prove2me | solution 1 for GlobalTheory.LogCris.Thick.i_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:47.378007+00:00
-- url     : https://prove2.me/submissions/fc06d0f8-a7f9-4aa8-8d8e-bec0dc9a8ada

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Thick
variable {L}
namespace GlobalTheory.LogCris.Thick
theorem _root_.solution (T : Thick L) {x : b.R} (hx : x ∈ b.I) : T.i x ∈ T.J :=
  T.compat.1 (Ideal.mem_map_of_mem T.i hx)
end GlobalTheory.LogCris.Thick
