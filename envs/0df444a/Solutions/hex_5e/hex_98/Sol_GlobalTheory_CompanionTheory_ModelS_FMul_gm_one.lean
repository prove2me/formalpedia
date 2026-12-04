-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.FMul.gm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:25:23.618138+00:00
-- url     : https://prove2.me/submissions/99d3a097-6d0d-4241-bb2b-a190271e933f

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_28.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionParabolicEquivariant
import Theorems.hex_ef.hex_ce.Thm_GlobalTheory_CompanionTheory_ModelS_FMul_ini_injective
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FMul
open GlobalTheory.CompanionTheory.ModelS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.FMul
theorem _root_.solution (j : Fin n) : gm j (1 : Mat n) = 1 := by
  have h : ((1 : Mat n).submatrix (ini j) id) * ((1 : Mat n).submatrix (ini j) id)ᴴ = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one,
      Matrix.submatrix_one _ (ini_injective j)]
  rw [gm, h, Matrix.det_one]
end GlobalTheory.CompanionTheory.ModelS.FMul
