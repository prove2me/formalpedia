-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.KC.zop_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:59:09.656634+00:00
-- url     : https://prove2.me/submissions/ca5fa3e9-9e38-4d49-90f6-1457b1af9558

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_74.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerComm
import Theorems.hex_ab.hex_f4.Thm_PositivityTheory_RgBcC_VC_KC_gel_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Set
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.RgBcC.VC.KC
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace PositivityTheory.RgBcC.VC.KC
theorem _root_.solution : ∀ (w : List (Bool × ℕ)) {f₁ f₂ : Mat n → V}, EqOn f₁ f₂ (GLs n) →
    EqOn (zOp w f₁) (zOp w f₂) (GLs n)
  | [], _, _, h => h
  | p :: w, _, _, h => by
    intro g hg
    exact gel_congr (solution w h) p.1 p.2 hg
end PositivityTheory.RgBcC.VC.KC
