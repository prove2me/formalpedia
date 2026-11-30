-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.IsLastRowUnit.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:39:05.341442+00:00
-- url     : https://prove2.me/submissions/e0c8eee7-7600-47f5-ab1c-0a9eadc7a195

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
namespace IsLastRowUnit
theorem _root_.solution {j : ℕ} {h : GL (Fin j) K} (hh : IsLastRowUnit (h : Matrix (Fin j) (Fin j) K)) :
    IsLastRowUnit ((h⁻¹ : GL (Fin j) K) : Matrix (Fin j) (Fin j) K) := by
  unfold IsLastRowUnit at *
  conv_lhs => rw [← hh]
  rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
end IsLastRowUnit
end GroundTheory.Automorphic.FourierWhittaker
