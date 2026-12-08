-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.PairMult.TopCycQ.annq_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:26:53.987169+00:00
-- url     : https://prove2.me/submissions/4da2b6a0-5eda-47d6-b6cb-928fea26e305

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_dd.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
noncomputable section
open Finset
open CompanionTheory.D.LK (Pos)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.TopCycQ
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (l : Lt n) (x : Cq n V) (B : Finset (Lt n)) :
    annq l x B = if l ∈ B then 0 else sgL l B • x (insert l B) := by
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
  | (try unfold annq; try unfold sgL; try unfold insert; first | rfl | ring | abel | norm_num | simp_all | grind)
