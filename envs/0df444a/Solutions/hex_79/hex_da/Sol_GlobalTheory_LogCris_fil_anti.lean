-- Prove2me | solution 1 for GlobalTheory.LogCris.fil_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:48:00.846147+00:00
-- url     : https://prove2.me/submissions/b48a6330-0b0d-4309-bacb-e4c442427c4b

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti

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
namespace GlobalTheory.LogCris
theorem _root_.solution (n : ℕ) {r r' : ℕ} (h : r ≤ r') : Fil L n r' ⊆ Fil L n r :=
  fun _ ⟨z, hz, hs⟩ => ⟨z, hz, fun s => Thick.pdPow_anti _ h (hs s)⟩
end GlobalTheory.LogCris
