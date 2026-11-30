-- Prove2me | solution 1 for GlobalTheory.UnfoldOrbits.tsum_setLIntegral_enorm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:52.953887+00:00
-- url     : https://prove2.me/submissions/7390b4ad-a28f-47ee-a30d-15648cdd16e9

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.UnfoldOrbits
theorem _root_.solution (μ : Measure G) (𝓕 : Set G) {Q : Type} [Countable Q]
    (T : Q → G → ℂ) (f : G → ℂ) (hTm : ∀ q, AEStronglyMeasurable (T q) μ)
    (hfm : AEStronglyMeasurable f μ) :
    ∑' q, ∫⁻ x in 𝓕, ‖f x * T q x‖ₑ ∂μ = ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ := by
  rw [← lintegral_tsum (f := fun q x => ‖f x * T q x‖ₑ) (fun q => ((hfm.mul (hTm q)).restrict).enorm)]
  congr 1
  funext x
  rw [← ENNReal.tsum_mul_left]
  simp only [enorm_mul]
end GlobalTheory.UnfoldOrbits
