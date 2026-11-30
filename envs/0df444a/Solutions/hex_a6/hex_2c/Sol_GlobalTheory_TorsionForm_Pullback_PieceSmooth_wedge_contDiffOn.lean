-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.PieceSmooth.wedge_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:47.752178+00:00
-- url     : https://prove2.me/submissions/2c4f7990-76c1-4fcf-92a4-e33bd596b516

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmoothStatement
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmoothStatement
import Definitions.hex_bc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmooth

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.PieceSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Pullback.PieceSmooth
theorem _root_.solution {m : ℕ} (i : Fin m) {U : Set (Pt E g)} {F : Pt E g → Ext m}
    (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (fun Q => wedge i (F Q)) U := by
  refine contDiffOn_pi.2 fun S => ?_
  by_cases hS : i ∈ S
  · simp only [wedge, hS, if_true]
    exact contDiffOn_const.mul (contDiffOn_pi.1 hF (S.erase i))
  · simp only [wedge, hS, if_false]
    exact contDiffOn_const
end GlobalTheory.TorsionForm.Pullback.PieceSmooth
