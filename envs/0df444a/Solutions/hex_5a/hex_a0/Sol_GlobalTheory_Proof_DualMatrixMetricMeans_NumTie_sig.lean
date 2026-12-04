-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.NumTie.sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:53.0449+00:00
-- url     : https://prove2.me/submissions/0219c448-6be8-40bf-bea3-0f372802f061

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.Proof.DualMatrixMetricMeans
namespace NumTie
theorem _root_.solution {O : FunData K Df} {E : Type} [Field E] [NumberField E]
    {S0 : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}
    {e : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → ℕ} {C b : ℝ} (h : NumTie O E S0 e C b) :
    depthSum S0 e = O.Sig0 C b := by
  obtain ⟨-, -, φ, hφ, hq⟩ := h
  unfold depthSum FunData.Sig0
  symm
  refine Finset.sum_nbij φ (fun q hq' => hφ.mapsTo hq') hφ.injOn hφ.surjOn fun q hq' => ?_
  rw [(hq q hq').1, (hq q hq').2]
end NumTie
end GlobalTheory.Proof.DualMatrixMetricMeans
