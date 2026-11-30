-- Prove2me | solution 1 for GlobalTheory.PhiEigenfun.slope_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:27:31.63849+00:00
-- url     : https://prove2.me/submissions/75713ba3-5e0e-43e8-ae70-0de2b8f6bc14

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
noncomputable section
open GlobalTheory GlobalTheory.PhiEigenfun
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
namespace GlobalTheory.PhiEigenfun
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (slope (fun t : ℂ => NormedSpace.exp (t • X)) 0) (𝓝[≠] 0) (𝓝 X) := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact hasDerivAt_iff_tendsto_slope.1 h
end GlobalTheory.PhiEigenfun
