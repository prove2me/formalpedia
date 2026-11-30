-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.den_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:12:11.225743+00:00
-- url     : https://prove2.me/submissions/9f17cb72-4e9e-4ab7-8db0-32d79a83cea1

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_b4.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparisonStatement
import Definitions.hex_1c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylDenominatorProductStatement
import Definitions.hex_2e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquaresStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdPairSumsEqSumPowersetScoreStatement
import Definitions.hex_43.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreTZeroEqLevelCountStatement
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOneStatement
import Definitions.hex_63.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicWeightsCoefficient
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_T_vandermonde_squares


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId
theorem _root_.solution (z : Fin n → ℂ) :
    (Matrix.of fun i j : Fin n => (z i ^ 2) ^ (n - 1 - (j : ℕ))).det =
      (Matrix.of fun i j : Fin n => z i ^ (n - 1 - (j : ℕ))).det * ∏ p ∈ prs n, (z p.1 + z p.2) :=
  GlobalTheory.T.vandermonde_squares z
end GlobalTheory.CompanionTheory.CoefId
