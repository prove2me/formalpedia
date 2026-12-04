-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TrueE.elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:32.921486+00:00
-- url     : https://prove2.me/submissions/ff8704bd-c3c3-435e-8ffb-96daca4f213a

import Mathlib
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotInhAbsOfGamLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open GlobalTheory.Mem GlobalTheory.Mem.Col2
namespace GlobalTheory.Core.Rk
namespace TrueE
theorem _root_.solution {Q : D7 → Prop}
    (h : ∀ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (w : World I l Z),
      IdE w.S.X → Q (I.rec7 l Z)) {D : D7} (hD : TrueE D) : Q D := by
  obtain ⟨B, X, I, l, Z, rfl, w, hw⟩ := hD
  exact h B X I l Z w hw
end TrueE
end GlobalTheory.Core.Rk
