-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.testMap_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:06:14.401371+00:00
-- url     : https://prove2.me/submissions/62458670-d221-4f29-a677-2fdbe56b0a37

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_23.hex_ba.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_ker_dualMat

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.Proof.DualMatrixMetricMeans
theorem _root_.solution (O : FunData K Df) {XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ}
    {vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K)} (h : LinTie O XM vm) :
    TestMap Df XM vm ↔ (∀ v, IsUnit (O.X' v).det) ∧ LeafKer O := by
  unfold TestMap LeafKer
  rw [h.2, ker_dualMat]
  refine and_congr_left fun _ => forall_congr' fun v => ?_
  have h1 := h.1 v
  rw [← Matrix.isUnit_iff_isUnit_det (O.X' v), ← Matrix.isUnit_nonsing_inv_iff, h1, Matrix.isUnit_nonsing_inv_iff,
    dualFrame, Matrix.isUnit_nonsing_inv_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
end GlobalTheory.Proof.DualMatrixMetricMeans
