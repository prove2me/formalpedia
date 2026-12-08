-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.PresSobA.expC_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:08.906861+00:00
-- url     : https://prove2.me/submissions/87ddf990-7f10-4f0b-bf75-49f29054a495

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_c4.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparison
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.SobGL.HaarDom
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem solution (X : Mat n) (t : ℝ) : (expC X t).val = NormedSpace.exp (t • X) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold expC; try unfold val; try unfold NormedSpace.exp; first | rfl | simp_all | ring | omega | grind | aesop)
