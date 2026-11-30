-- Prove2me | solution 1 for GlobalTheory.LogCris.Thick.pdPow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:36.266599+00:00
-- url     : https://prove2.me/submissions/be84a994-ca1e-4551-bdea-d618fe49c535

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
theorem _root_.solution (T : Thick L) : T.pdPow 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨[], by simp, by simp, by simp⟩
end GlobalTheory.LogCris.Thick
