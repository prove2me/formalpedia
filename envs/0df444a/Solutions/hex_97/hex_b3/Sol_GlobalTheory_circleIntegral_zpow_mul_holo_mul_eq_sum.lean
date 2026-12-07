-- Prove2me | solution 1 for GlobalTheory.circleIntegral_zpow_mul_holo_mul_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:28:42.669119+00:00
-- url     : https://prove2.me/submissions/f36e83b6-ff1f-4465-8681-d18a954dbfb4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_75.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CircleIntegralZpowMulHoloMulEqSum
import Theorems.hex_ca.hex_1f.Thm_GlobalTheory_circleIntegral_zpow_mul_holo_sum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X : Type} (s₀ : ℂ) (r : ℝ) (V : Set ℂ)
    (χ : ℂ → ℂ) (Φ : ℂ → X → ℂ) : 0 < r → IsOpen V →
    Metric.closedBall s₀ r ⊆ V → DifferentiableOn ℂ χ V → (∀ g, DifferentiableOn ℂ (Φ · g) V) →
    ∀ j : ℤ, ∃ c : ℕ → ℂ, ∀ g, circleIntegral (fun z => (z - s₀) ^ j * (χ z * Φ z g)) s₀ r =
      ∑ i ∈ Finset.range (-j).toNat, c i * circleIntegral (fun z => (z - s₀) ^ (j + i) * Φ z g) s₀ r :=
  fun hr hV hball hχ hΦ j =>
    circleIntegral_zpow_mul_holo_sum s₀ r V Φ hr hV hball hΦ _ χ j hχ rfl
end GlobalTheory
