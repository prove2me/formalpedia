-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.ZJoint.pres_zOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:51:42.541608+00:00
-- url     : https://prove2.me/submissions/5dc45b09-97d0-417a-8738-2d58c31e7598

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Theorems.hex_35.hex_2f.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_Pres_comp
import Theorems.hex_1e.hex_49.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_pres_gel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.ZJoint
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.ZJoint
theorem _root_.solution (w : List (Bool × ℕ)) : Pres (V := V) (zOp (n := n) w) := by
  induction w with
  | nil => exact fun U hU => hU
  | cons p w ih => exact (pres_gel p.1 p.2).comp ih
end GlobalTheory.CompanionTheory.WaveMult.ZJoint
