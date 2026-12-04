-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.ok_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:06.251921+00:00
-- url     : https://prove2.me/submissions/0f94e48d-0390-4f71-b2bf-c09a8b5f7ed1

import Definitions.hex_e2.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
import Theorems.hex_89.hex_e5.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_add
import Theorems.hex_33.hex_ab.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_int_add
import Theorems.hex_92.hex_8c.Thm_CCRuleCW_good_add
import Theorems.hex_c1.hex_c5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_int_add
import Theorems.hex_14.hex_52.Thm_Formalism_FourierDecayAlt_P_NFRO_good_add
import Theorems.hex_aa.hex_50.Thm_Formalism_FourierDecayAlt_P_S3x8_int_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
variable {μ ℓ}
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (hℓ : Continuous ℓ) {T T' : Module.End ℂ (V1 E)} (h : OK μ ℓ T) (h' : OK μ ℓ T') :
    OK μ ℓ (T + T') := fun Φ f hΦ hf =>
  ⟨good_add (h Φ f hΦ hf).1 (h' Φ f hΦ hf).1, int_add hℓ (h Φ f hΦ hf).1 (h' Φ f hΦ hf).1 (h Φ f hΦ hf).2
    (h' Φ f hΦ hf).2⟩
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
