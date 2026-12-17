-- Prove2me | solution 1 for GlobalTheory.HodgeInvGood.norm_mul_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:36:40.560972+00:00
-- url     : https://prove2.me/submissions/96bd6cc5-367c-4f15-8c46-6ee1ddeef00a

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_8c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricGramMatrixLocalHolomorphicImPart
import Definitions.hex_6a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBoundStatement
import Definitions.hex_30.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBoundStatement
import Definitions.hex_1e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvEntryNormLeOfSubSmulOnePosSemidefStatement
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDetOfRealLeFactorialMulPowStatement
import Definitions.hex_0f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInverseRealSymmetricGramStatement
import Definitions.hex_2e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDerivChernConnectionInverseSymmetricGStatement
import Definitions.hex_cf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PoincareNormCoordinateVectorMulLengthLeFiveStatement
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PuncturedPolydiscSumNegLogEqAndGeLogTwoStatement
import Definitions.hex_53.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvHodgeMetricGramMumfordGoodGrowthBoundaryChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.HodgeInvGood
open GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram GlobalTheory.HermFrame
theorem _root_.solution {g : ℕ} (P Q : Matrix (Fin g) (Fin g) ℂ) (p q : ℝ) (hP : ∀ i j, ‖P i j‖ ≤ p)
    (hQ : ∀ i j, ‖Q i j‖ ≤ q) (i j : Fin g) : ‖(P * Q) i j‖ ≤ g * (p * q) := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, P i k * Q k j‖ ≤ ∑ k, ‖P i k * Q k j‖ := norm_sum_le _ _
  _ ≤ ∑ k : Fin g, p * q := Finset.sum_le_sum (fun k _ => by
      rw [norm_mul]; exact mul_le_mul (hP i k) (hQ k j) (norm_nonneg _) ((norm_nonneg _).trans (hP i k)))
  _ = g * (p * q) := by simp
