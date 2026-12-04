-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.scalarLowerBound_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:23.984571+00:00
-- url     : https://prove2.me/submissions/55fb5faa-f1c5-4c79-9a98-28b180abb4a7

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_f4.hex_cc.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_meanInf_mono
import Theorems.hex_fc.hex_1a.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_meanInf_const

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
theorem _root_.solution [IsTotallyComplex K] (hW : Df.WF) (S : IndefRows Df) (C f m N L La : ℝ) :
    ScalarLowerBound hW S C f m N L La ↔
      C * f * m * N ^ 2 * La ≤ 3 * C * f * m * N ^ 2 * L ∧ ∀ v, -(C * f * m * N ^ 2 * La) ≤ lamMin hW S v := by
  unfold ScalarLowerBound
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨by linarith, h3⟩
  · rintro ⟨h2, h3⟩
    refine ⟨?_, by linarith, h3⟩
    have := meanInf_mono (K := K) h3
    rwa [meanInf_const] at this
end GlobalTheory.Proof.DualMatrixMetricMeans
