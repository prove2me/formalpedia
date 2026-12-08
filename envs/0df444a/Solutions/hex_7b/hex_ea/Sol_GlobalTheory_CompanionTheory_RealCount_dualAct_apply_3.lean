-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RealCount.dualAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:53.72303+00:00
-- url     : https://prove2.me/submissions/1cc0a8da-a8ca-41e1-91b1-9460fa574d43

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_6f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ}
theorem solution (E : KMod n) (T : E.V →L[ℂ] E.V) (v) :
    dualAct E T v = dualCoord E ((dualCoord E).symm v ∘L T) := by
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
  | (try unfold dualAct; try unfold dualCoord; try unfold symm; first | rfl | simp_all | ring | omega | grind | aesop)
