-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_const_mul_79c62b350026
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:50:18.639041+00:00
-- url     : https://prove2.me/submissions/897cf971-8fec-43b8-8e8f-55132a38101a

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution (A : FinHolAtlas D U) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : Fin A.n → U → ℝ≥0∞) :
    chartIntegral A (fun k x => c * f k x) = c * chartIntegral A f := by
  unfold chartIntegral
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => lintegral_const_mul' c _ hc
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
