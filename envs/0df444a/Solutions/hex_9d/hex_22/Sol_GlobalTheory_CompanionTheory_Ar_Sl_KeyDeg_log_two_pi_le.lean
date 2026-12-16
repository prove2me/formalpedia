-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg.log_two_pi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:39.042389+00:00
-- url     : https://prove2.me/submissions/a11ef6b1-35ef-4f48-8638-4d2906d2b7f2

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExactKeyFormulaProofStatement
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_45.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugate
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_1c.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonvanishingSectionFieldExtStatement
import Definitions.hex_fa.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyInputFromPpDataStatement
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyOverLieBasisDegreeStatement
import Definitions.hex_01.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreePpDataStatement
import Definitions.hex_22.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeMetricFrameInnerStatement
import Definitions.hex_fe.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannFormStatement
import Definitions.hex_42.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedDegreeGramDetStatement
import Definitions.hex_69.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreeOfBadReduction
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
theorem _root_.solution : Real.log (2 * Real.pi) ≤ 4 := by
  have hpos : (0:ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_le_iff_le_exp hpos]
  have h1 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h16 : (2:ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have hp := Real.pi_le_four
  rw [h4]
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
