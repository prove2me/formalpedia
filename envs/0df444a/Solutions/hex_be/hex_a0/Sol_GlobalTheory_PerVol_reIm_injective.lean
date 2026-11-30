-- Prove2me | solution 1 for GlobalTheory.PerVol.reIm_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:22:58.742724+00:00
-- url     : https://prove2.me/submissions/2e4ceaea-7ff1-4058-aba2-810e1bc0a0ab

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.PerVol
namespace GlobalTheory.PerVol
theorem _root_.solution {g : ℕ} : Function.Injective (reIm (g := g)) := by
  intro z w h
  funext i
  apply Complex.ext
  · exact congrFun h (Sum.inr i)
  · exact congrFun h (Sum.inl i)
end GlobalTheory.PerVol
