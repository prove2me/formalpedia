-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.numL_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:05:51.754432+00:00
-- url     : https://prove2.me/submissions/27785f32-770b-4d07-abab-f34ccf3710e3

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_ec.hex_9d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InfinitePlaceDepthSums_numLa_eq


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
theorem _root_.solution (E : Type) [Field E] [NumberField E] {x : ℝ} (ε : ℝ) (hx : 0 < x) :
    numL x ε + Real.log x ≤ numLa E x ε := by
  rw [numLa_eq E ε hx]
  have : 1 ≤ rootDiscr E := by
    refine Real.one_le_rpow ?_ (by positivity)
    exact_mod_cast Int.one_le_abs (discr_ne_zero E)
  linarith [Real.log_nonneg this]
end GlobalTheory.Proof.DualMatrixMetricMeans
