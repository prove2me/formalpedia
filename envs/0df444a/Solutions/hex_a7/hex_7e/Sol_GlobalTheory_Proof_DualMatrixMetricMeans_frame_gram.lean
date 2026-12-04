-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.frame_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:51.17469+00:00
-- url     : https://prove2.me/submissions/b3e21ac6-405a-4e55-b5e2-024265873216

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
namespace GlobalTheory.Proof.DualMatrixMetricMeans
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (X G : Matrix n n ℂ) (hX : IsUnit X.det)
    (h : (X⁻¹)ᴴ * X⁻¹ = G) : X * Xᴴ = G⁻¹ := by
  rw [← h, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hX, ← Matrix.conjTranspose_nonsing_inv,
    Matrix.nonsing_inv_nonsing_inv _ hX]
end GlobalTheory.Proof.DualMatrixMetricMeans
