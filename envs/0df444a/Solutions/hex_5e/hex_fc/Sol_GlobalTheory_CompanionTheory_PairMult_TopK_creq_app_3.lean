-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.PairMult.TopK.creq_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:03:18.541819+00:00
-- url     : https://prove2.me/submissions/04e044b4-798c-43a2-807e-d0c1d4b75284

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory.CompanionTheory.PairMult
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.TopK
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (l : Lt n) (x : Cq n V) (B : Finset (Lt n)) :
    creq l x B = if l ∈ B then sgL l B • x (B.erase l) else 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold creq; try unfold sgL; try unfold B.erase; first | rfl | ring | abel | norm_num | simp_all | grind)
