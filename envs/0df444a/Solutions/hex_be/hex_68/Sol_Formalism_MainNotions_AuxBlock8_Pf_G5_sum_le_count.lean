-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.sum_le_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:02.110076+00:00
-- url     : https://prove2.me/submissions/cb6589f3-3116-4b05-a576-af48e03c3cc4

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
import Theorems.hex_39.hex_a0.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_card_prB_le
import Theorems.hex_21.hex_58.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_mem_prB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (S : Finset ℕ) (y c : ℝ) (hy : 0 ≤ y) (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) (hf : ∀ p ∈ S, f p ≤ c) : ∑ p ∈ S, f p ≤ c * (y + 2) := by
  have hsub : S ⊆ prB (y + 1) := fun p hp => mem_prB.2 ⟨(hS p hp).1, by have := (hS p hp).2; linarith⟩
  have h1 : (S.card : ℝ) ≤ y + 2 := by
    have h2 : (S.card : ℝ) ≤ ((prB (y + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have h3 := card_prB_le (y + 1) (by linarith)
    linarith
  have h4 := Finset.sum_le_card_nsmul S f c hf
  rw [nsmul_eq_mul] at h4
  nlinarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
