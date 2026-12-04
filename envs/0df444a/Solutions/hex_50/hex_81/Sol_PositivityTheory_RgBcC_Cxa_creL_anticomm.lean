-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxa.creL_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:38:23.895102+00:00
-- url     : https://prove2.me/submissions/b2dd249d-cf23-4575-8c3e-06f3b00030ca

import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
import Definitions.hex_7c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxa
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem solution (v w : Md n → ℂ) : creL n v * creL n w = -(creL n w * creL n v) := by
  have key : ∀ v w : Md n → ℂ, creL n v * creL n w =
      matL n (LinearMap.mul ℂ (abelian₂ n) (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w)) := by
    intro v w
    simp only [creL, matL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [← LinearMap.toMatrix_mul]
    congr 1
    ext x
    simp [mul_assoc]
  rw [key, key, ← map_neg, ← map_neg]
  congr 2
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
