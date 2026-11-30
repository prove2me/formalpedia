-- Prove2me | solution 1 for GlobalTheory.FibreLinear.integral_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:18.289519+00:00
-- url     : https://prove2.me/submissions/3aa512ec-953a-4199-847a-a0d0ae8a5fc1

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
import Theorems.hex_53.hex_bb.Thm_GlobalTheory_FibreLinear_rank_of_stack
import Theorems.hex_ec.hex_dd.Thm_GlobalTheory_FibreLinear_sliceData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreLinear
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] GlobalTheory.FibreLinear.t2Space_of_isNonarchimedeanLocalField'
namespace GlobalTheory.FibreLinear
theorem _root_.solution {ρ e d : ℕ}
    [MeasurableSpace (Matrix (Fin e) (Fin d) k)] [BorelSpace (Matrix (Fin e) (Fin d) k)]
    (μ : Measure (Matrix (Fin e) (Fin d) k)) [μ.IsAddHaarMeasure]
    (Θ : fullRk k (ρ + e) d) :
    (fun Y₁ : Matrix (Fin ρ) (Fin d) k => ∫ Y₂, Θ.1 (stack (Y₁, Y₂)) ∂μ) ∈ fullRk k ρ d := by
  obtain ⟨h1, h2, K, hK, h3⟩ := sliceData Θ.1 Θ.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact h2.comp (fun f => ∫ Y₂, f Y₂ ∂μ)
  · refine HasCompactSupport.intro hK fun Y₁ hY₁ => ?_
    simp only [h3 Y₁ hY₁, integral_zero]
  · intro Y₁ hY₁
    have : ∀ Y₂, Θ.1 (stack (Y₁, Y₂)) = 0 := fun Y₂ =>
      Θ.2.2 _ fun h => hY₁ (rank_of_stack Y₁ Y₂ h)
    simp only [this, integral_zero]
end GlobalTheory.FibreLinear
